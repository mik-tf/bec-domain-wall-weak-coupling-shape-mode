# 1D Two-Component BEC Domain Wall: Exact beta = 3 Spectrum and Weak-Coupling Discrete Shape-Mode Existence

**Author:** Michaël Perreault (ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658)), Independent researcher

Version 1.0.1, 2026-12-29.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25798696.svg)](https://doi.org/10.5281/zenodo.25798696)

**Licenses:** Manuscript and figures under CC BY 4.0 (`LICENSE-paper.md`); Lean 4 formalization and C99/Python verification scripts under MIT (`LICENSE`).

## Main Results

1. **Exact complete discrete spectrum at $\beta = 3$:** For the explicit stationary domain wall $(f_1, f_2) = (\frac{1-\tanh x}{2}, \frac{1+\tanh x}{2})$ at $\beta = 3$, the linearized Hessian $L_+$ decouples in sum and difference coordinates into $-\frac{1}{2}\partial_x^2 + 2$ and $-\frac{1}{2}\partial_x^2 + 2 - 3\,\mathrm{sech}^2 x$. Two-step Darboux/SUSY factorization establishes that the complete discrete spectrum is $\{0, \frac{3}{2}\}$ (translation zero mode and exact internal shape mode $(\tanh x\,\mathrm{sech}\,x, -\tanh x\,\mathrm{sech}\,x)$), accompanied by the bounded threshold resonance $(2 - 3\,\mathrm{sech}^2 x, -(2 - 3\,\mathrm{sech}^2 x))$ at the essential spectrum edge $2$.
2. **Weak-coupling discrete shape-mode existence ($\beta \to 1^+$):** For $d := \beta - 1 > 0$ sufficiently small, testing $(L_+/d - 1)$ on compactly supported cutoffs of the exchange-even angular trial $h(v, -u)$ in scaled coordinate $t = \sqrt{2d}\,x$ yields
   $$\limsup_{d \to 0^+} \frac{Q}{d} \le \int_{-\infty}^{\infty} \left(\frac{9}{8}\,\mathrm{sech}^4 t - \frac{3}{4}\,\mathrm{sech}^2 t\right)\tanh^2 t\,dt = -\frac{1}{5} < 0,$$
   proving existence of a positive discrete internal shape mode strictly below the continuum edge $\beta - 1$ for all sufficiently small $\beta - 1 > 0$.

## Verification

- Standalone Lean 4.36.0 (`lean/`, zero Mathlib, zero custom axioms, `leanchecker` verified, self-contained `lean/Challenge.lean`).
- Symbolic SymPy, 50-digit `mpmath`, and FD/BVP verification (`code/verify_bec_wall.py`).
- Zero-libm IEEE-754 outward-rounded C99 certifier (`code/cert_bec_wall.c`, `-O0 == -O2 == UBSan+ASan`, 4/4 sabotage rejections).
