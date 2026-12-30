#!/usr/bin/env python3
"""Compile, binary-audit, and parity-verify the zero-libm C99 certifier
(-O0 == -O2 == UBSan, FMA=0, hwsqrt=0, x87=0, libm=0).

Creates an exclusive per-run child directory under --build-dir (or
$C99_BUILD_DIR, or $XDG_CACHE_HOME) so caller directories and the
repository tree are never modified or deleted.
"""
import argparse
import hashlib
import os
import re
import subprocess
import sys
import time
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent.parent
CODE_DIR = PAPER_DIR / "code"

CFLAGS_BASE = [
    "-std=c99",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-fno-fast-math",
    "-ffp-contract=off",
    "-frounding-math",
    "-mno-fma",
    "-mno-80387",
    "-fno-builtin",
    "-fno-math-errno",
]

FMA_RE = re.compile(r"^v?(?:fmadd|fmsub|fnmadd|fnmsub|fmaddsub|fmsubadd)")
HWSQRT_RE = re.compile(r"^v?sqrt(?:sd|ss|pd|ps)")
X87_RE = re.compile(r"^f(?:ld|st|add|sub|mul|div|sqrt|sin|cos|yl2x|2xm1|ptan|patan)")


def audit_binary(bin_path: Path, is_san: bool) -> None:
    dis = subprocess.run(["objdump", "-d", str(bin_path)], capture_output=True, text=True, check=True).stdout
    fma = hwsqrt = x87 = 0
    for ln in dis.splitlines():
        parts = ln.split("\t")
        if len(parts) >= 3:
            mnem = parts[2].strip().split()[0]
            if FMA_RE.match(mnem):
                fma += 1
            if HWSQRT_RE.match(mnem):
                hwsqrt += 1
            if X87_RE.match(mnem):
                x87 += 1
    elf = subprocess.run(["readelf", "-d", str(bin_path)], capture_output=True, text=True, check=True).stdout
    ldd = subprocess.run(["ldd", str(bin_path)], capture_output=True, text=True, check=True).stdout
    libm_elf = elf.count("libm")
    libm_ldd = ldd.count("libm")
    print(f"{bin_path.name}: FMA={fma} hwsqrt={hwsqrt} x87={x87} libm_elf={libm_elf} libm_ldd={libm_ldd}")
    assert fma == 0, f"FMA nonzero in {bin_path}"
    assert hwsqrt == 0, f"hwsqrt nonzero in {bin_path}"
    assert x87 == 0, f"x87 nonzero in {bin_path}"
    assert libm_elf == 0, f"libm in ELF {bin_path}"
    if not is_san:
        assert libm_ldd == 0, f"libm in ldd {bin_path}"


def default_build_root() -> Path:
    env_dir = os.environ.get("C99_BUILD_DIR")
    if env_dir:
        return Path(env_dir)
    return Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))


def create_exclusive_run_dir(root: Path) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    for attempt in range(32):
        candidate = root / f".bec_wall_run_{os.getpid()}_{time.time_ns()}_{attempt}"
        try:
            candidate.mkdir(parents=False, exist_ok=False)
            return candidate
        except FileExistsError:
            continue
    raise RuntimeError(f"Could not allocate exclusive run directory under {root}")


def main() -> int:
    ap = argparse.ArgumentParser(description="Compile, audit, and replay C99 certifier in an exclusive child directory.")
    ap.add_argument("--build-dir", type=Path, default=None, help="Parent directory under which an exclusive run folder is created")
    args = ap.parse_args()

    build_root = args.build_dir or default_build_root()
    run_dir = create_exclusive_run_dir(build_root)
    src = CODE_DIR / "cert_bec_wall.c"
    bins = {
        "O0": run_dir / ".cert_bec_wall_O0",
        "O2": run_dir / ".cert_bec_wall_O2",
        "san": run_dir / ".cert_bec_wall_san",
    }
    try:
        subprocess.run(["gcc", *CFLAGS_BASE, "-O0", "-o", str(bins["O0"]), str(src)], check=True)
        subprocess.run(["gcc", *CFLAGS_BASE, "-O2", "-o", str(bins["O2"]), str(src)], check=True)
        subprocess.run(
            ["gcc", *CFLAGS_BASE, "-O1", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-o", str(bins["san"]), str(src)],
            check=True,
        )
        for tag, bp in bins.items():
            audit_binary(bp, is_san=(tag == "san"))

        outs = {}
        for tag, bp in bins.items():
            r = subprocess.run([str(bp), "--self-test"], capture_output=True, text=True, check=True)
            assert r.returncode == 0, "control run pass check failed"
            outs[tag] = r.stdout

        assert outs["O0"] == outs["O2"], "O0 vs O2 mismatch!"
        assert outs["O2"] == outs["san"], "O2 vs UBSan mismatch!"
        assert "SABOTAGE FAIL" not in outs["O2"], "sabotaged mutant failure check triggered"
        assert outs["O2"].count("SABOTAGE REJECTED PASS:") == 4, "sabotaged mutant reject check failed"
        digest = hashlib.sha256(outs["O2"].encode("utf-8")).hexdigest()
        print(outs["O2"], end="")
        print(f"PARITY -O0 == -O2 == UBSan: BYTE-IDENTICAL PASS (sha256={digest})")
        return 0
    finally:
        for bp in bins.values():
            if bp.exists():
                bp.unlink()
        if run_dir.exists():
            run_dir.rmdir()


if __name__ == "__main__":
    sys.exit(main())
