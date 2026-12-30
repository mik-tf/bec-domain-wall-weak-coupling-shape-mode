# Reproducible build and verification Makefile for:
# 1D Two-Component BEC Domain Wall: Exact beta = 3 Spectrum and
# Weak-Coupling Discrete Shape-Mode Existence

CC      := gcc
PYTHON  := python3
CFLAGS_BASE := -std=c99 -Wall -Wextra -Werror \
               -fno-fast-math -ffp-contract=off -frounding-math \
               -mno-fma -mno-80387 -fno-builtin -fno-math-errno

BUILD_DIR ?= $(CURDIR)/results
BIN_O0  := $(BUILD_DIR)/.cert_bec_wall_O0
BIN_O2  := $(BUILD_DIR)/.cert_bec_wall_O2
BIN_SAN := $(BUILD_DIR)/.cert_bec_wall_san

.PHONY: all build audit parity verify-sympy verify-mpmath verify-boundary figures check-sums verify clean

all: build audit parity

build: $(BIN_O0) $(BIN_O2) $(BIN_SAN)

$(BIN_O0): code/cert_bec_wall.c code/iv_bec.h
	mkdir -p "$(BUILD_DIR)"
	$(CC) $(CFLAGS_BASE) -O0 -o "$@" code/cert_bec_wall.c

$(BIN_O2): code/cert_bec_wall.c code/iv_bec.h
	mkdir -p "$(BUILD_DIR)"
	$(CC) $(CFLAGS_BASE) -O2 -o "$@" code/cert_bec_wall.c

$(BIN_SAN): code/cert_bec_wall.c code/iv_bec.h
	mkdir -p "$(BUILD_DIR)"
	$(CC) $(CFLAGS_BASE) -O1 -fsanitize=undefined,address -fno-sanitize-recover=all -o "$@" code/cert_bec_wall.c

audit: build
	@set -e; \
	for b in "$(BIN_O0)" "$(BIN_O2)" "$(BIN_SAN)"; do \
	  mnem=$$(objdump -d "$$b" | awk -F '\t' 'NF >= 3 { split($$3, a, /[[:space:]]+/); print a[1] }'); \
	  elf=$$(readelf -d "$$b"); \
	  ldout=$$(ldd "$$b"); \
	  fma=$$(printf '%s\n' "$$mnem" | grep -cE '^v?(fmadd|fmsub|fnmadd|fnmsub|fmaddsub|fmsubadd)' || true); \
	  hws=$$(printf '%s\n' "$$mnem" | grep -cE '^v?sqrt(sd|ss|pd|ps)' || true); \
	  x87=$$(printf '%s\n' "$$mnem" | grep -cE '^f(ld|st|add|sub|mul|div|sqrt|sin|cos|yl2x|2xm1|ptan|patan)' || true); \
	  libm_elf=$$(printf '%s\n' "$$elf" | grep -c 'libm' || true); \
	  libm_ldd=$$(printf '%s\n' "$$ldout" | grep -c 'libm' || true); \
	  echo "$$b: FMA=$$fma hwsqrt=$$hws x87=$$x87 libm_elf=$$libm_elf libm_ldd=$$libm_ldd"; \
	  test "$$fma" -eq 0; \
	  test "$$hws" -eq 0; \
	  test "$$x87" -eq 0; \
	  test "$$libm_elf" -eq 0; \
	  if [ "$$b" != "$(BIN_SAN)" ]; then test "$$libm_ldd" -eq 0; fi; \
	done

parity: build
	@set -e; \
	"$(BIN_O0)" --self-test > "$(BUILD_DIR)/.spot_O0.txt"; \
	"$(BIN_O2)" --self-test > "$(BUILD_DIR)/.spot_O2.txt"; \
	ASAN_OPTIONS=detect_leaks=0 "$(BIN_SAN)" --self-test > "$(BUILD_DIR)/.spot_san.txt"; \
	cmp "$(BUILD_DIR)/.spot_O0.txt" "$(BUILD_DIR)/.spot_O2.txt"; \
	cmp "$(BUILD_DIR)/.spot_O2.txt" "$(BUILD_DIR)/.spot_san.txt"; \
	sha256sum "$(BUILD_DIR)/.spot_O2.txt"; \
	rm -f "$(BUILD_DIR)/.spot_O0.txt" "$(BUILD_DIR)/.spot_O2.txt" "$(BUILD_DIR)/.spot_san.txt"; \
	echo "PARITY -O0 == -O2 == UBSan+ASan: BYTE-IDENTICAL PASS"

verify-sympy:
	$(PYTHON) -B code/verify_bec_wall.py --sympy-only

verify-mpmath:
	$(PYTHON) -B code/verify_bec_wall.py

verify-boundary:
	$(PYTHON) -B code/verify_bec_wall.py --boundary-scan

figures:
	$(PYTHON) -B figures/make_figures.py

check-sums:
	cd results && sha256sum -c SHA256SUMS

verify:
	bash verify.sh

clean:
	rm -f "$(BIN_O0)" "$(BIN_O2)" "$(BIN_SAN)" "$(BUILD_DIR)/.spot_O0.txt" "$(BUILD_DIR)/.spot_O2.txt" "$(BUILD_DIR)/.spot_san.txt"
