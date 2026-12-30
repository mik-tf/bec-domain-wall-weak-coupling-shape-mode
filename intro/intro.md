---
title: "When Quantum Domain Walls Breathe: Internal Shape Modes From Exact Solvability to Weak Coupling"
description: "An accessible introduction to internal shape modes of domain walls in two-component Bose-Einstein condensates, why the exactly solvable coupling beta = 3 resolves the spectrum in closed form, and how a stretched-coordinate energy argument proves a shape eigenvalue exists right above beta = 1."
author: "Michaël Perreault"
date: "2026-12-29"
format: "article"
toc: false
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "When Quantum Domain Walls Breathe"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    \usepackage{needspace}
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** A planar domain wall separating two immiscible Bose-Einstein condensates in one dimension supports an amplitude curvature operator $L_+$ whose continuous radiation spectrum begins at $\min(2, \beta - 1)$. At the solvable coupling $\beta = 3$, two-step Darboux factorization resolves the complete discrete spectrum $\{0, \frac{3}{2}\}$ and edge resonances at $2$. Near the miscibility threshold $\beta \to 1^+$, rescaling space into stretched coordinates cancels divergent $1/(\beta - 1)$ contributions and yields a variational test integral equal to $-\frac{1}{5} < 0$, proving a positive discrete shape mode exists strictly below the continuum edge for all sufficiently small $\beta - 1 > 0$. It accompanies the research article *1D Two-Component BEC Domain Wall: Exact beta = 3 Spectrum and Weak-Coupling Discrete Shape-Mode Existence*.

**Keywords.** Two-component Bose-Einstein condensates, domain wall, internal shape mode, Darboux factorization, weak-coupling asymptotics, Lean 4.

*Version 1.0.1, 2026-12-29. DOI: [10.5281/zenodo.25798696](https://doi.org/10.5281/zenodo.25798696). Companion introduction. This work is licensed under CC BY 4.0.*

# What the wall looks like in equations {-}

In dimensionless units, the two density-amplitude profiles $(u(x), v(x))$ solve $-\frac{1}{2}u'' + (u^2 + \beta v^2 - 1)u = 0$ and $-\frac{1}{2}v'' + (v^2 + \beta u^2 - 1)v = 0$ for $\beta > 1$, approaching $(1, 0)$ far left and $(0, 1)$ far right. Small amplitude perturbations around the wall are governed by the static energy-curvature (Hessian) operator $L_+$, whose continuous band starts at $E_{\mathrm{edge}} = \min(2, \beta - 1)$. Zero energy rigidly translates the wall without changing its shape, whereas any symmetric-exchange discrete eigenvalue strictly in $(0, E_{\mathrm{edge}})$ corresponds to a localized internal shape eigenmode of $L_+$.

# Exact solvability at $\beta = 3$ {-}

At $\beta = 3$, $f_1(x) = \frac{1}{2}(1 - \tanh x)$ and $f_2(x) = \frac{1}{2}(1 + \tanh x)$ decouple the linearized system into a repulsive free channel $-\frac{1}{2}\partial_x^2 + 2$ above $2$ and an attractive Pöschl-Teller potential well $V_{\mathrm{diff}}(x) = 2 - 3\,\mathrm{sech}^2 x$.

![Internal shape mode trapped in the beta = 3 potential well and sampled shape-mode branch.](figures/fig1_bec_wall_overview.pdf){#fig:overview width=84%}

Two steps of Darboux ladder factorization solve $V_{\mathrm{diff}}$ completely: the translation zero mode sits at $E_0 = 0$, a single localized shape mode $(\tanh x\,\mathrm{sech}\,x, -\tanh x\,\mathrm{sech}\,x)$ sits at $E_1 = \frac{3}{2}$, and non-decaying resonances sit at $E_{\mathrm{edge}} = 2$. These panels connect that benchmark state to the sampled branch across $\beta \in [1.01, 10]$.

# No lower birth gap near $\beta = 1$ {-}

Near the miscibility threshold $\beta \to 1^+$, the domain wall widens proportionally to $1/\sqrt{2(\beta - 1)}$. Rescaling space into the stretched coordinate $t = \sqrt{2(\beta - 1)}\,x$ makes the two condensates trace a near-circular arc $u^2 + v^2 = 1 - O(\beta - 1)$ with a small, uniformly localized radial dip bounded by an explicit hyperbolic barrier.

Testing the rescaled energy operator against localized angular twists $h(t)(v, -u)$ cancels every divergent $1/(\beta - 1)$ term algebraically and leaves a sign-changing limiting integrand whose weighted integral over the real line equals $-\frac{1}{5} < 0$. By the Rayleigh-Ritz variational principle, this negative energy test guarantees that the shape eigenvalue already exists strictly below the continuum edge $\beta - 1$ for every sufficiently small $\beta - 1 > 0$: there is no lower birth threshold $\beta_* > 1$.

# Use of AI {-}

Gemini (Google), ChatGPT (OpenAI), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {-}

The full proofs, Lean 4 formalization, symbolic checks, and C99 interval certificate accompany the main article (to be published at https://github.com/mik-tf/bec-domain-wall-weak-coupling-shape-mode).

# References {-}

**[ABCP15]** S. Alama, L. Bronsard, A. Contreras, and D. E. Pelinovsky, *Domain walls in the coupled Gross-Pitaevskii equations*, Arch. Ration. Mech. Anal. **215** (2015), no. 2, 579-610, arXiv:1309.1222.

**[AS17]** A. Aftalion and C. Sourdis, *Interface layer of a two-component Bose-Einstein condensate*, Commun. Contemp. Math. **19** (2017), no. 5, 1650052, arXiv:1509.08328.

**[CH01]** S. Coen and M. Haelterman, *Domain Wall Solitons in Binary Mixtures of Bose-Einstein Condensates*, Phys. Rev. Lett. **87** (2001), 140401, doi:10.1103/PhysRevLett.87.140401.

**[CKS95]** F. Cooper, A. Khare, and U. Sukhatme, *Supersymmetry and quantum mechanics*, Phys. Rept. **251** (1995), no. 5-6, 267-385, doi:10.1016/0370-1573(94)00080-M.
