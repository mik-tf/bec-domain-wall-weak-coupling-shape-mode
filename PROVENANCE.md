# Provenance Record

- **Chain:** `rode-math v1`
- **Paper ID:** `bec-domain-wall-weak-coupling-shape-mode`
- **Title:** 1D Two-Component BEC Domain Wall: Exact beta = 3 Spectrum and Weak-Coupling Discrete Shape-Mode Existence
- **Author:** Michaël Perreault (ORCID 0009-0003-0017-7658)
- **Author model family:** Gemini (Google)
- **Referee model family:** ChatGPT (OpenAI) and Grok (xAI)
- **Priority auditor model family:** ChatGPT (OpenAI)
- **Writing reviewer model family:** Qwen (Alibaba)
- **Lean toolchain:** `leanprover/lean4:v4.36.0` (verified on remote x86_64 Linux build host via `lake build`, `lake env leanchecker BecDomainWall`, and `lake env lean AxiomsCheck.lean`, plus `lean-challenge-check` on `lean/Challenge.lean`)
- **Literature check:** six-source MT-375 literature query on 2026-12-30 UTC (exit 0; supplemented by targeted pre-2010 and peer-reviewed checks)

## Formalized Lean 4 Theorems (`lean/BecDomainWall`, 5 theorems, 0 sorry in proof modules, 0 custom axioms)

All five theorem statements match `lean/Challenge.lean` identically (`Challenge.lean` carries specification stubs replaced and proved with zero `sorry` inside `BecDomainWall.lean` and `BecDomainWall/*.lean`, validated via `lean-challenge-check`), and depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`, verified by `lake env leanchecker BecDomainWall` (`lean/leanchecker.txt`). Their conditional algebraic scope over `FieldOps R` is:

1. `BecDomainWall.beta3_profile_exact`: Checks the algebraic $\beta = 3$ profile differential polynomial residuals for $(f_1, f_2) = (\frac{1-t}{2}, \frac{1+t}{2})$ given $s = 1 - t^2$ and supplied expressions for $f_1'', f_2''$.
2. `BecDomainWall.beta3_decoupling_factorization`: Checks sum/difference decoupling $L_+ \simeq L_{\mathrm{sum}} \oplus L_{\mathrm{diff}}$ and two-step Darboux polynomial-differential identities $A_2^* A_2 = L_{\mathrm{diff}}$, $A_2 A_2^* = A_1^* A_1 + \frac{3}{2}$, $A_1 A_1^* + \frac{3}{2} = L_{\mathrm{sum}}$ for supplied functions/derivatives $\xi, \eta, \psi, \psi', \psi''$.
3. `BecDomainWall.beta3_shape_mode_exact`: Checks the algebraic eigenvalue relations for $\phi_0 = s$, $\phi_1 = t\,\sigma$ (for arbitrary scale $\sigma$ matching $\mathrm{sech}\,x$), and $\phi_{\mathrm{res}} = 2 - 3s$ given supplied derivatives.
4. `BecDomainWall.weak_coupling_quadratic_form_identity`: Conditional on $d \ne 0$, $S = u^2 + v^2 \ne 0$, first integral $u'^2 + v'^2 = m^2/(2d) + u^2 v^2$, and polar kinetic relation $S^2 \theta'^2 = S(u'^2 + v'^2) - \frac{1}{4}S'^2$, verifies the $S''$ identity, the $1/d$ cancellation in $\langle \Phi, (L_+/d - 1)\Phi \rangle$ for $\Phi = H(v, -u)$, $p^2 + h^2 = 1$, and $q_{\mathrm{core}} = 2m^2/d - Sm - S'^2/S$.
5. `BecDomainWall.weak_coupling_limit_integral_neg`: Checks the polynomial derivative of $\frac{1}{8}y^3 - \frac{9}{40}y^5$ and evaluates its endpoint difference $-\frac{1}{5} < 0$.

## Unformalized-Prose Lemma Inventory

All calculus differentiation/integration bridges, Sobolev operator domains, and functional-analytic / ODE arguments reside in `paper.md` Sections 1-3:
- **Spectral background (`sec.intro`, `lem.coop`):** Cited & new (checked by ChatGPT (OpenAI) and Grok (xAI)). Cited essential spectrum via half-line decoupled restriction, finite-rank resolvent change, and relatively compact perturbations [Tes14, Section 6.4]; cited wall existence/positivity/monotonicity ($u' < 0 < v'$) and simple translation kernel from [ABCP15, Theorems 1.1, 3.1], with cited monotone uniqueness modulo translation from [AS17, Proposition 7.1]. New Lemma 2.1's corrected $+4\beta u v\,\xi\eta$ divergence identity (cross-checked in SymPy S5) together with the $\chi_R \Psi$ cutoff integration-by-parts argument establish $L_+ \ge 0$ and $\ker L_+ = \mathrm{span}\{\Psi_0\}$.
- **Darboux operator domains (`thm.beta3`, `sec.proof1`):** New (checked by ChatGPT (OpenAI) and Grok (xAI)). Closedness of $A_j, A_j^*$ on graph domain $H^1(\mathbb{R})$, self-adjoint products on $H^2(\mathbb{R})$, polar-decomposition isospectrality $\sigma(A_j^* A_j)\setminus\{0\} = \sigma(A_j A_j^*)\setminus\{0\}$, and absence of eigenvalues in $\sigma(L_{\mathrm{sum}}) = [2, \infty)$.
- **Weak-coupling asymptotics (`lem.od`, `lem.qform`, `thm.weak`, `sec.proof2`):** New (checked by ChatGPT (OpenAI) and Grok (xAI)). Radial truncation $S \le 1$, comparison against $(u_0, v_0)$, AM-GM Modica-Mortola bound $1 - S_{\min} \le (8d)^{1/4}$, elliptic maximum principle on $-d w_d'' + (3S-1)w_d = \frac{3}{2}S^2 p^2$, differential inequalities for $(S\theta')^2 - \frac{c}{4}\sin^2(2\theta)$, integration by parts in $H^1$, $L^2$ test estimate $\|w_d - \frac{3}{4}p^2\|_{L^2} = O(d)$, $L^1$/dominated convergence to $-1/5$, smooth exponential $H^1$ cutoff $\tilde{\eta}_a(t) = \exp(-ad\sqrt{1+t^2})$ yielding $\liminf_{d\to 0^+} (d - E_1(1+d))/d^3 \ge 1/100$, and Rayleigh-Ritz eigenvalue existence in $(0, d)$.

## Priority Audit and Prior-Art Comparison

- **Priority auditor model family:** ChatGPT (OpenAI), who inspected the proof bodies and intermediate estimates of adjacent papers `[ABCP15]`, `[AS17]`, `[Sou18]`, `[CPP18]`, `[DMZ11]`, and `[MNT90]` (pp. 7246-7252, Eqs. (3.26) and (3.30)) alongside the `[CH01]` abstract (not merely titles or keywords); Grok (xAI) independently verified the mathematical proofs and ledger exclusions in the private referee record.
- **Priority verdict:** CLEAR (not anticipated by prior literature).

- **[ABCP15] (Alama-Bronsard-Contreras-Pelinovsky, `arXiv:1309.1222`, ARMA 2015):** Establishes symmetric existence, decay, positivity, monotonicity, simple translation kernel (`[ABCP15, Theorems 1.1 and 3.1]`), and linear/spectral stability, while citing `[MNT90]` and `[DMZ11]` for the explicit $\beta = 3$ profile in Section 1 and disclaiming general uniqueness near Remark 1.2. Does not compute the complete discrete spectrum `{0, 3/2}` at $\beta = 3$ via Darboux factorization or prove weak-coupling subedge shape-mode existence as $\beta \to 1^+$.
- **[AS17] (Aftalion-Sourdis, `arXiv:1509.08328`, CCM 2017):** Proves monotone uniqueness modulo translation for all $\beta > 1$ (`[AS17, Proposition 7.1]`) and uniform positive spectral gap in the strong-segregation regime $\beta \to \infty$ (`[AS17, Theorem 1.2]`).
- **[Sou18] (Sourdis, `arXiv:1611.04470`, EJDE 2018):** Weak separation asymptotics for the two-component BEC profile (`[Sou18, Theorem 4.1]`), without discrete subedge shape-mode existence for $L_+$.
- **[CPP18] (Contreras-Pelinovsky-Plum, `arXiv:1702.00701`, SIAM J. Math. Anal. 2018):** Weighted spectral problems (`Section 3` and `Appendix A`) for orbital stability of domain walls, distinct from the unweighted amplitude Hessian $L_+$.
- **[DMZ11] (Dror-Malomed-Zeng, `arXiv:1109.3509`, Phys. Rev. E 84, 046602, 2011):** Studies 1D and radial domain walls and vortices in linearly coupled NLS/GP systems, stability conditions, exact solutions at special parameters, and inter-wall interactions (referenced in `[ABCP15, Section 1]`); does not analyze the complete $\beta = 3$ discrete Darboux spectrum of the uncoupled-phase wall Hessian $L_+$ or weak-coupling subedge birth as $\beta \to 1^+$.
- **[MNT90] (Malomed-Nepomnyashchy-Tribelsky, Phys. Rev. A 42, 7244-7263, 1990):** Derives coupled real Ginzburg-Landau amplitude equations for convection domain boundaries, identifies exact $\tanh$-type domain-boundary profiles (pp. 7246-7252), and linearizes the amplitudes in Eq. (3.30), without enumerating discrete positive bound states of $L_+$ or establishing weak-coupling internal shape-mode existence.
- **[CH01] (Coen-Haelterman, Phys. Rev. Lett. 87, 140401, 2001):** Investigates trapped immiscible binary-BEC domain-wall solitons via coupled Gross-Pitaevskii equations and examines numerical stationary profiles and collision/modulational dynamics; contains no spectral theorem for $\{0, 3/2\}$ at $\beta = 3$ or asymptotic $d^3/100$ shape-mode existence proof as $\beta \to 1^+$.
- Independent priority status and referee verdicts across rounds are recorded in the private review archive.

## Verification Artifacts

- `lean/leanchecker.txt` & `lean/axioms_check.txt`: External kernel (`lake env leanchecker BecDomainWall`) and axiom audits bound to SHA-256 digests of `lean/Challenge.lean`, `lean/BecDomainWall.lean`, and `lean/BecDomainWall/*.lean`.
- `results/sympy_exact.txt`: SymPy symbolic checks S1-S9 (including S8b $q_{\mathrm{core}}$ rewrite).
- `results/boundary_scan.txt`: Parameter and parity checks B1-B4 across $d \in [10^{-6}, 2]$.
- `results/bvp_sweep.txt`: Complete Python verification log (S1-S9, B1-B4, 50-digit mpmath M1-M2, SciPy BVP sweep across $\beta \in [1.01, 10]$, full-vector Newton FD residual `< 1e-10`, and domain-truncation stability checks `|E(T=28)-E(T=38)| < 2e-14` at `beta in {1.05, 2, 3}` and `|E(T=34)-E(T=44)| = 4.592e-12` at `beta = 10`).
- `results/mpmath_crosscheck.txt`: Minimal `math`-venv execution log (S1-S9, B1-B4, 50-digit mpmath M1-M2, and Pure-NumPy FD symmetric eigenvalue check across $\beta \in [1.05, 6.0]$).
- `results/c99_cert_O2.txt`: Zero-libm C99 interval verification (`-O0 == -O2 == UBSan` byte-identical in `replay_c99.py` plus `-O0 == -O2 == UBSan+ASan` via `Makefile`, 0 FMA/hwsqrt/x87/libm, 4/4 sabotage rejections).
- `results/pdf_build_check.txt`: Build verification report from `mdtexpdf` (`0 errors, 0 missing characters, 0 overfull lines or pages, 0 undefined references`) plus `paper-lint`, `bib-check`, and `pdf-clean-check` results for both PDFs.
- `results/SHA256SUMS`: Cryptographic SHA-256 digests for all five verified computational result files.
