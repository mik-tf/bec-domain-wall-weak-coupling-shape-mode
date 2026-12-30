#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

FAST=0
if [ "${1:-}" = "--fast" ]; then
  FAST=1
fi

CFG_ROOT="${XDG_CONFIG_HOME:-$HOME/.config}"
_PC_TOOL="paper-check"
_VENV_BIN="venvs/math/bin/python3"
MATH_PY="${MATH_PYTHON:-$CFG_ROOT/$_PC_TOOL/$_VENV_BIN}"
BVP_PY="${BVP_PYTHON:-python3}"

if [ ! -x "$MATH_PY" ] && ! command -v "$MATH_PY" >/dev/null 2>&1; then
  echo "Required pure-NumPy/mpmath interpreter missing: $MATH_PY"
  exit 1
fi
if [ ! -x "$BVP_PY" ] && ! command -v "$BVP_PY" >/dev/null 2>&1; then
  echo "Required SciPy BVP interpreter missing: $BVP_PY"
  exit 1
fi

if [ "$FAST" -eq 0 ]; then
  BUILD_ROOT="${C99_BUILD_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}}"
  case "$BUILD_ROOT" in
    *[[:space:]\*\?\[\]\'\"\\\;\|\&\$\`]*)
      echo "Unsupported characters in C99_BUILD_DIR for GNU Make targets: $BUILD_ROOT"
      exit 1
      ;;
  esac
  mkdir -p "$BUILD_ROOT"
  RUN_BUILD_DIR=""
  attempt=0
  while [ "$attempt" -lt 32 ]; do
    cand="${BUILD_ROOT%/}/.bec_wall_make_$$_$(date +%s%N)_${attempt}"
    if mkdir "$cand" 2>/dev/null; then
      RUN_BUILD_DIR="$cand"
      break
    fi
    attempt=$((attempt + 1))
  done
  if [ -z "$RUN_BUILD_DIR" ]; then
    echo "Failed to create exclusive build directory under $BUILD_ROOT"
    exit 1
  fi
  cleanup_run_dir() {
    if [ -n "$RUN_BUILD_DIR" ] && [ -d "$RUN_BUILD_DIR" ]; then
      rm -f \
        "$RUN_BUILD_DIR/.cert_bec_wall_O0" \
        "$RUN_BUILD_DIR/.cert_bec_wall_O2" \
        "$RUN_BUILD_DIR/.cert_bec_wall_san" \
        "$RUN_BUILD_DIR/.spot_O0.txt" \
        "$RUN_BUILD_DIR/.spot_O2.txt" \
        "$RUN_BUILD_DIR/.spot_san.txt"
      rmdir "$RUN_BUILD_DIR" 2>/dev/null || true
    fi
  }
  trap cleanup_run_dir EXIT
  make BUILD_DIR="$RUN_BUILD_DIR" audit
  make BUILD_DIR="$RUN_BUILD_DIR" parity
  cleanup_run_dir
fi

c99_out="$("$BVP_PY" -B code/replay_c99.py)"
if ! printf '%s\n' "$c99_out" | grep -q "ALL 4 SABOTAGE MUTANTS REJECTED + CONTROL PASSED"; then
  echo "sabotage mutant check failed"
  exit 1
fi
printf '%s\n' "$c99_out" | cmp -s - results/c99_cert_O2.txt || { echo "C99 output differs from results/c99_cert_O2.txt"; exit 1; }

sympy_out="$("$MATH_PY" -B code/verify_bec_wall.py --sympy-only)"
printf '%s\n' "$sympy_out" | cmp -s - results/sympy_exact.txt || { echo "SymPy output differs from results/sympy_exact.txt"; exit 1; }

boundary_out="$("$MATH_PY" -B code/verify_bec_wall.py --boundary-scan)"
printf '%s\n' "$boundary_out" | cmp -s - results/boundary_scan.txt || { echo "Boundary output differs from results/boundary_scan.txt"; exit 1; }

fd_out="$("$MATH_PY" -B code/verify_bec_wall.py)"
if ! printf '%s\n' "$fd_out" | grep -q "Pure-NumPy FD Profile"; then
  echo "Pure-NumPy FD cross-check signature missing"
  exit 1
fi
printf '%s\n' "$fd_out" | cmp -s - results/mpmath_crosscheck.txt || { echo "mpmath/FD output differs from results/mpmath_crosscheck.txt"; exit 1; }

bvp_out="$("$BVP_PY" -B code/verify_bec_wall.py)"
if ! printf '%s\n' "$bvp_out" | grep -q "SciPy solve_bvp"; then
  echo "SciPy solve_bvp cross-check signature missing"
  exit 1
fi
printf '%s\n' "$bvp_out" | cmp -s - results/bvp_sweep.txt || { echo "BVP output differs from results/bvp_sweep.txt"; exit 1; }

(cd results && sha256sum -c SHA256SUMS)
echo "VERIFY ALL PASS"
