---
title: "1D Two-Component BEC Domain Wall: Exact beta = 3 Spectrum and Weak-Coupling Discrete Shape-Mode Existence"
description: "Complete discrete spectrum {0, 3/2} and threshold resonance 2 of the two-component BEC domain wall Hessian at beta = 3 via Darboux factorization, together with a rigorous proof that a positive discrete internal shape mode exists strictly below the continuum edge beta - 1 for all sufficiently small beta - 1 > 0."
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
header_title: "1D Two-Component BEC Domain Wall Shape Mode"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    \usepackage{needspace}
    \numberwithin{theorem}{section}\numberwithin{lemma}{section}
    \makeatletter\AtBeginDocument{\let\c@corollary\c@theorem\let\thecorollary\thetheorem}\makeatother
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We determine the exact discrete spectrum at $\beta = 3$ and prove weak-coupling discrete shape-mode existence for the amplitude Hessian $L_+$ of a 1D two-component Bose-Einstein condensate domain wall $(u, v)$ ($\beta > 1$), which obeys $L_+ \ge 0$, $\sigma_{\mathrm{ess}}(L_+) = [\min(2, \beta - 1), \infty)$, and $\ker L_+ = \mathrm{span}\{(u', v')\}$. First, at $\beta = 3$ where $(f_1, f_2) = (\tfrac{1}{2}(1 - \tanh x), \tfrac{1}{2}(1 + \tanh x))$, sum/difference coordinates decouple $L_+$ into $-\frac{1}{2}\partial_x^2 + 2$ and $-\frac{1}{2}\partial_x^2 + 2 - 3\,\mathrm{sech}^2 x$; two-step Darboux factorization via $A_j = \frac{1}{\sqrt{2}}(\partial_x + j\tanh x)$ on $H^1(\mathbb{R})$ ($j = 2, 1$) yields the complete discrete spectrum $\{0, \frac{3}{2}\}$ (translation mode and internal shape mode $(\tanh x\,\mathrm{sech}\,x, -\tanh x\,\mathrm{sech}\,x)$) and threshold resonances at $2$. Second, as $d := \beta - 1 \to 0^+$ in $t = \sqrt{2d}\,x$ with $h = (u^2 - v^2)/(u^2 + v^2)$, testing $L_+/d - 1$ on cutoffs $\Phi_{R_d}$ of $h(v, -u)$ ($R_d = 1/d^2$) gives $\limsup_{d \to 0^+} Q/d \le \int_{\mathbb{R}} (\frac{9}{8}\mathrm{sech}^4 t - \frac{3}{4}\mathrm{sech}^2 t)\tanh^2 t\,dt = -\frac{1}{5} < 0$; a smooth exponential $H^1$ cutoff $\tilde{\eta}_a(t) = \exp(-ad\sqrt{1+t^2})$ then yields $\liminf_{d\to 0^+}(\beta - 1 - E_1(\beta))/(\beta - 1)^3 \ge \frac{1}{100}$. Thus $L_+$ admits a positive discrete shape mode $0 < E_1(\beta) < \beta - 1$ for all sufficiently small $\beta - 1 > 0$, ruling out any birth threshold $\beta_* > 1$. Algebraic identities are formalized in standalone Lean 4.36.0 modules (conditional on field and derivative axioms, zero sorry, zero custom axioms) alongside SymPy, 50-digit mpmath, finite-difference/BVP samples on $\beta \in [1.01, 10]$, and a zero-libm C99 interval certifier.

**Keywords.** Two-component Bose-Einstein condensates, coupled Gross-Pitaevskii equations, domain wall, internal shape mode, Darboux factorization, weak-coupling asymptotics, Lean 4.

**MSC 2020.** 35Q55, 35P05, 34L40, 81Q60.

*Version 1.0.1, 2026-12-29. DOI: [10.5281/zenodo.25798696](https://doi.org/10.5281/zenodo.25798696). Preprint. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

In one spatial dimension, a stationary domain wall separating two segregated Bose-Einstein condensates (see e.g. [CH01] for binary condensates, [MNT90] for convection patterns, [DMZ11] for linearly coupled nonlinear systems, and [ABCP15, AS17, Sou18, CPP18] for mathematical analysis) is a smooth heteroclinic solution $(u, v) : \mathbb{R} \to (0, \infty)^2$ of the coupled Gross-Pitaevskii system
$$-\frac{1}{2} u'' + (u^2 + \beta v^2 - 1) u = 0, \qquad -\frac{1}{2} v'' + (v^2 + \beta u^2 - 1) v = 0, \tag{1.1}$$
with dimensionless interspecies repulsion parameter $\beta > 1$ and asymptotic states
$$\lim_{x \to -\infty} (u(x), v(x)) = (1, 0), \qquad \lim_{x \to +\infty} (u(x), v(x)) = (0, 1). \tag{1.2}$$
By [ABCP15, Theorems 1.1 and 3.1], for every $\beta > 1$ there exists a positive monotone symmetric energy-minimizing domain wall solving (1.1)-(1.2) with $v(x) = u(-x)$ and $u'(x) < 0 < v'(x)$ for all $x \in \mathbb{R}$, exponentially decaying tails, a nonnegative Hessian with simple translation kernel, and the explicit closed-form profile at $\beta = 3$ (noted in [ABCP15, Section 1] with credit to [MNT90] and Dror-Malomed-Zeng [DMZ11]); uniqueness up to translation among monotone domain walls holds for all $\beta > 1$ by [AS17, Proposition 7.1] (whereas [ABCP15, Remark 1.2] notes that general uniqueness remains open there). Weak-separation profile asymptotics as $\beta \to 1^+$ via invariant-manifold analysis are established in [Sou18, Theorem 4.1], uniform positive spectral gaps above zero in strong segregation are established in [AS17, Theorem 1.2], and weighted spectral problems for orbital stability are analyzed in [CPP18]. Linearizing the real (amplitude) sector around $(u, v)$ yields the self-adjoint matrix Schrödinger operator on $L^2(\mathbb{R}; \mathbb{R}^2)$ with form domain $H^1(\mathbb{R}; \mathbb{R}^2)$ and operator domain $H^2(\mathbb{R}; \mathbb{R}^2)$:
$$L_+ := \begin{pmatrix} -\frac{1}{2}\partial_x^2 + 3 u^2 + \beta v^2 - 1 & 2\beta u v \\ 2\beta u v & -\frac{1}{2}\partial_x^2 + 3 v^2 + \beta u^2 - 1 \end{pmatrix}. \tag{1.3}$$
Because $(u, v)(-\infty) = (1, 0)$ and $(u, v)(+\infty) = (0, 1)$ decay exponentially to the asymptotic homogeneous states, the potential matrix approaches $\mathrm{diag}(2, \beta - 1)$ at $-\infty$ and $\mathrm{diag}(\beta - 1, 2)$ at $+\infty$. Separating $\mathbb{R}$ into $(-\infty, 0) \cup (0, \infty)$ with the asymptotic constant potential kept fixed changes the resolvent by a finite-rank boundary perturbation, and the exponentially decaying potential differences are relatively compact with respect to $-\partial_x^2 + I$; hence Weyl's theorem [Tes14, Section 6.4] yields the essential spectrum
$$\sigma_{\mathrm{ess}}(L_+) = [\min(2, \beta - 1), \infty). \tag{1.4}$$

While profile existence, monotonicity, and weighted orbital/pinning stability are established in [ABCP15, AS17, CPP18], the unweighted amplitude Hessian $L_+$ leaves two natural spectral questions: completing the classical kink calculation of the exact discrete spectrum on the known $\beta = 3$ profile, and establishing whether a positive discrete eigenvalue exists strictly below the continuum edge $\beta - 1$ for sufficiently small $\beta - 1 > 0$.

Notice an important dynamical distinction with the full Bogoliubov-de Gennes (BdG) linearization $\mathcal{J}\mathcal{L}$, where $\mathcal{L} = \mathrm{diag}(L_+, L_-)$ and $\mathcal{J} = \left(\begin{smallmatrix} 0 & I \\ -I & 0 \end{smallmatrix}\right)$. Since $L_- = \mathrm{diag}(-\frac{1}{2}\partial_x^2 + u^2 + \beta v^2 - 1, -\frac{1}{2}\partial_x^2 + v^2 + \beta u^2 - 1)$ annihilates $(u, v)$ formally and $(u, v)$ approaches $(1, 0)$ and $(0, 1)$ at $\mp\infty$, $\sigma_{\mathrm{ess}}(L_-) = [0, \infty)$ has zero gap (and the populated far-field channels support continuous dispersion $\pm i \sqrt{(k^2/2)(k^2/2 + 2)}$). Consequently, a positive discrete eigenvalue $E_1(\beta) \in (0, \min(2, \beta - 1))$ of $L_+$ must not be interpreted as an isolated BdG frequency in a spectral gap. In this paper, we analyze the self-adjoint Hessian $L_+$ directly and resolve both questions completely in Theorems 1.1 and 1.2.

```{=latex}
\begin{theorem}[Exact $\beta = 3$ complete discrete spectrum]\label{thm.beta3}
At $\beta = 3$, the explicit profile $(f_1, f_2)(x) = \bigl(\frac{1 - \tanh x}{2}, \frac{1 + \tanh x}{2}\bigr)$ solves (1.1)-(1.2). Under the orthogonal sum/difference transformation $\xi_\pm = (\xi \pm \eta)/\sqrt{2}$, the Hessian $L_+$ decouples into $L_{\mathrm{sum}} \oplus L_{\mathrm{diff}}$, where
\[
L_{\mathrm{sum}} = -\frac{1}{2}\partial_x^2 + 2, \qquad L_{\mathrm{diff}} = -\frac{1}{2}\partial_x^2 + 2 - 3\,\mathrm{sech}^2 x.
\]
Consequently:
\begin{enumerate}[label=(\arabic*)]
\item $\sigma_{\mathrm{ess}}(L_+) = [2, \infty)$, and $L_{\mathrm{sum}}$ has purely continuous spectrum $[2, \infty)$.
\item With closed Darboux ladder operators $A_j := \frac{1}{\sqrt{2}}(\partial_x + j\tanh x)$ and $A_j^* := \frac{1}{\sqrt{2}}(-\partial_x + j\tanh x)$ on domain $H^1(\mathbb{R})$, one has on $H^2(\mathbb{R})$ the operator identities $L_{\mathrm{diff}} = A_2^* A_2$, $A_2 A_2^* = A_1^* A_1 + \frac{3}{2}$, and $A_1 A_1^* + \frac{3}{2} = L_{\mathrm{sum}}$.
\item The complete discrete spectrum of $L_+$ is $\{0, \frac{3}{2}\}$, with both eigenvalues simple and spanned respectively by the exchange-odd translation mode $\Phi_0(x) = (\mathrm{sech}^2 x, -\mathrm{sech}^2 x)$ at $E_0 = 0$ and the exchange-even internal shape mode $\Phi_1(x) = (\tanh x\,\mathrm{sech}\,x, -\tanh x\,\mathrm{sech}\,x)$ at $E_1 = \frac{3}{2}$.
\item At the continuum edge $E = 2$, $L_{\mathrm{diff}}$ and $L_{\mathrm{sum}}$ admit the bounded non-$L^2$ threshold resonances $\phi_{\mathrm{res}}(x) = 2 - 3\,\mathrm{sech}^2 x \to 2$ ($x \to \pm\infty$) and $1$, respectively.
\end{enumerate}
\end{theorem}
```

<!-- statement
id: thm-beta3
label: PROVED
certificate: results/sympy_exact.txt
-->

```{=latex}
\begin{theorem}[Weak-coupling discrete shape-mode existence for $\beta \to 1^+$]\label{thm.weak}
Let $d := \beta - 1 > 0$. In the scaled variable $t := \sqrt{2d}\,x$, set $S(t) := u(t)^2 + v(t)^2 = 1 - m(t)$, polar angle $\theta(t)$ with $(u, v) = \sqrt{S}(\cos\theta, \sin\theta)$, and double-angle cosine $h(t) := (u(t)^2 - v(t)^2)/S(t) = \cos(2\theta(t))$. Testing $L_+/d - 1$ against compactly supported exchange-even cutoffs $\Phi_{R_d}(t) = \chi_{R_d}(t)\,h(t)\,(v(t), -u(t))$ with $R_d = 1/d^2$ gives for $Q := \langle \Phi_{R_d}, (L_+/d - 1)\Phi_{R_d}\rangle_{L^2(dt)}$:
\[
\begin{aligned}
\limsup_{d \to 0^+} \frac{Q}{d}
&\le \int_{-\infty}^{\infty} \left(\frac{9}{8}\,\mathrm{sech}^4 t - \frac{3}{4}\,\mathrm{sech}^2 t\right)\tanh^2 t\,dt = -\frac{1}{5} < 0.
\end{aligned}
\]
Moreover, using the smooth exponential $H^1$ cutoff $\tilde{\eta}_a(t) = \exp(-a d\sqrt{1+t^2})$ with $a = \frac{1}{10}$, every sufficiently small $d > 0$ satisfies $\Phi_{\tilde{\eta}_a} \perp \ker L_+$ and admits at least one discrete eigenvalue $E_1(\beta)$ of $L_+$ in the exchange-even sector obeying
\[
0 < E_1(\beta) < \beta - 1, \qquad \liminf_{d \to 0^+} \frac{d - E_1(1+d)}{d^3} \ge \frac{1}{100}.
\]
In particular, there is no positive lower birth threshold $\beta_* > 1$ for discrete shape-mode existence.
\end{theorem}
```

<!-- statement
id: thm-weak
label: PROVED
certificate: results/sympy_exact.txt
-->

To visualize the spectral picture of Theorems 1.1 and 1.2 before turning to the proofs, Figure 1 displays the symmetric $\beta = 3$ wall structure alongside its discrete modes and edge resonance.

![Exact beta = 3 wall structure, potential well, discrete eigenmodes, and threshold resonance.](figures/fig1_beta3_spectrum_and_modes.pdf){#fig:beta3 width=100%}

<!-- audio-description
Two-panel figure for the exactly solvable beta = 3 benchmark. Panel (a) plots the symmetric condensate profiles f_1(x) = (1 - tanh x)/2 decaying from 1 to 0 and f_2(x) = (1 + tanh x)/2 rising from 0 to 1 alongside the shaded attractive Poschl-Teller difference-channel potential well V_diff(x) = 2 - 3 sech^2 x dropping from the continuum edge E_edge = 2 to a minimum of -1 at the wall center. Panel (b) plots the normalized discrete eigenmodes and edge resonance inside V_diff(x): the exchange-odd nodeless translation zero mode Phi_0 proportional to sech^2 x at E_0 = 0, the exchange-even odd-parity localized internal shape mode Phi_1 proportional to tanh x sech x at E_1 = 3/2, and the bounded non-square-integrable threshold resonance phi_res(x) = 2 - 3 sech^2 x dipping to -1 at x = 0 and tending smoothly to +2 at both ends at the continuum edge E_edge = 2.
-->

In Figure 1, the symmetric wall profiles $(f_1, f_2)$ create the exact Pöschl-Teller well $V_{\mathrm{diff}}(x) = 2 - 3\,\mathrm{sech}^2 x$ trapping the translation zero mode $E_0 = 0$ and internal shape mode $E_1 = \frac{3}{2}$ below the threshold resonance $\phi_{\mathrm{res}}(x)$ at $E_{\mathrm{edge}} = 2$, while Figure 2 below illustrates Theorem 1.2 alongside discrete numerical sample eigenvalues across $\beta \in [1.01, 10]$.

# Cooperative positivity and the exact $\beta = 3$ spectrum {#sec.beta3}

## Positivity and simplicity of the translation zero mode {#sec.coop}

Let $\mathcal{R}$ denote the unitary self-adjoint spatial-component exchange involution on $L^2(\mathbb{R}; \mathbb{R}^2)$,
$$(\mathcal{R}\Phi)(x) := (\eta(-x), \xi(-x)) \qquad \text{for } \Phi(x) = (\xi(x), \eta(x)). \tag{2.1}$$
Because $v(x) = u(-x)$, the operator $L_+$ commutes with $\mathcal{R}$, decomposing $L^2(\mathbb{R}; \mathbb{R}^2)$ orthogonally into the exchange-even subspace $\mathcal{H}_+ = \{\Phi : \mathcal{R}\Phi = +\Phi\}$ and the exchange-odd subspace $\mathcal{H}_- = \{\Phi : \mathcal{R}\Phi = -\Phi\}$. Since $u'(x) = -v'(-x)$, the translation zero mode $\Psi_0(x) = (u'(x), v'(x))$ satisfies
$$(\mathcal{R}\Psi_0)(x) = (v'(-x), u'(-x)) = (-u'(x), -v'(x)) = -\Psi_0(x),$$
so $\Psi_0 \in \mathcal{H}_-$ belongs strictly to the exchange-odd sector.

```{=latex}
\begin{lemma}[Cooperative quadratic-form positivity]\label{lem.coop}
For every $\beta > 1$, define $\phi_1 := -u' > 0$, $\phi_2 := v' > 0$, and $b := 2\beta u v > 0$. Writing any compactly supported smooth pair $(\xi, \eta) \in C_c^\infty(\mathbb{R}; \mathbb{R}^2)$ as $(\xi, \eta) = (\alpha \phi_1, -\gamma \phi_2)$ with $\alpha, \gamma \in C_c^\infty(\mathbb{R})$, one has the exact pointwise identity
\[
\begin{aligned}
\frac{1}{2}(\xi'^2 + \eta'^2) + V_1 \xi^2 + V_2 \eta^2 + 4\beta u v\,\xi \eta
&= \frac{1}{2}\bigl(\phi_1^2 \alpha'^2 + \phi_2^2 \gamma'^2\bigr) + b\,\phi_1 \phi_2 (\alpha - \gamma)^2 \\
&\quad + \frac{d}{dx}\left[\frac{1}{2}\bigl(\alpha^2 \phi_1 \phi_1' + \gamma^2 \phi_2 \phi_2'\bigr)\right],
\end{aligned}
\]
where $V_1 = \frac{1}{2}\phi_1''/\phi_1 + b\,\phi_2 / \phi_1$ and $V_2 = \frac{1}{2}\phi_2''/\phi_2 + b\,\phi_1 / \phi_2$. Consequently, $L_+ \ge 0$ and $\ker L_+ = \mathrm{span}\{\Psi_0\}$ is one-dimensional; in particular, the restriction $L_+|_{\mathcal{H}_+}$ is strictly positive-definite on $H^1(\mathbb{R}; \mathbb{R}^2) \cap \mathcal{H}_+$.
\end{lemma}
```

<!-- statement
id: lem-coop
label: PROVED
certificate: results/sympy_exact.txt
-->

```{=latex}
\begin{proof}
Differentiating (1.1) with respect to $x$ shows that $L_+ \Psi_0 = 0$, i.e., $-\frac{1}{2}\phi_1'' + V_1 \phi_1 - b \phi_2 = 0$ and $-\frac{1}{2}\phi_2'' + V_2 \phi_2 - b \phi_1 = 0$ for $\phi_1 = -u'$ and $\phi_2 = v'$, where $V_1 = 3u^2 + \beta v^2 - 1$, $V_2 = 3v^2 + \beta u^2 - 1$, and $b = 2\beta u v$. By [ABCP15, Theorem 3.1], $u' < 0 < v'$ and $u, v > 0$ globally on $\mathbb{R}$, so $\phi_1, \phi_2 > 0$ everywhere and $V_1, V_2$ match the expressions stated in the lemma. Note that the quadratic form of (1.3) has cross-term $2(2\beta uv)\xi\eta = 4\beta uv\,\xi\eta = 2b\,\xi\eta$. Substituting $\xi = \alpha \phi_1$ and $\eta = -\gamma \phi_2$ makes $2b\,\xi\eta = -2b\,\phi_1\phi_2\alpha\gamma$ and produces the stated divergence identity identically (checked in sign-conjugated coordinates by SymPy S5). Integrating over $\mathbb{R}$ and using density of $C_c^\infty$ in $H^1(\mathbb{R}; \mathbb{R}^2)$ yields $\langle \Phi, L_+ \Phi \rangle \ge 0$ for all $\Phi \in H^1(\mathbb{R}; \mathbb{R}^2)$. If $\Psi \in \ker L_+ \subset H^2$, take smooth even cutoffs $\chi_R(x) = \chi(x/R)$ ($\chi \in C_c^\infty([-2,2])$, $\chi|_{[-1,1]} \equiv 1$). Integrating $\chi_R^2 \Psi \cdot L_+ \Psi = 0$ by parts gives $\langle \chi_R \Psi, L_+ (\chi_R \Psi)\rangle = \frac{1}{2}\int_{\mathbb{R}} |\chi_R'|^2 |\Psi|^2\,dx \to 0$ as $R \to \infty$. On any fixed compact interval $[-M, M]$, $b, \phi_1, \phi_2$ have strictly positive lower bounds and $\chi_R \equiv 1$ for $R \ge M$, so applying the identity to $\chi_R \Psi$ forces $\alpha' = \gamma' = 0$ and $\alpha = \gamma$ identically on $[-M, M]$ for every $M > 0$. Thus $\Psi$ is a constant multiple of $(\phi_1, -\phi_2) = -\Psi_0$. Since $\Psi_0 \in \mathcal{H}_-$, $\ker(L_+|_{\mathcal{H}_+}) = \{0\}$.
\end{proof}
```

## Proof of Theorem 1.1: decoupling and Darboux factorization at $\beta = 3$ {#sec.proof1}

```{=latex}
\begin{proof}[Proof of Theorem~\ref{thm.beta3}]
Let $\beta = 3$, $t := \tanh x$, $s := \mathrm{sech}^2 x = 1 - t^2$, $f_1 = (1 - t)/2$, and $f_2 = (1 + t)/2$. Since $f_1' = -s/2$, $f_1'' = s t$, and $f_2'' = -s t$, direct polynomial substitution in $(t, s)$ gives
\[
-\frac{1}{2} f_1'' + (f_1^2 + 3 f_2^2 - 1) f_1 = 0, \qquad -\frac{1}{2} f_2'' + (f_2^2 + 3 f_1^2 - 1) f_2 = 0,
\]
and the asymptotic limits $(1, 0)$ at $-\infty$ and $(0, 1)$ at $+\infty$ hold identically.

Under the unitary matrix $U = \frac{1}{\sqrt{2}}\left(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\right)$ defining $\xi_\pm = (\xi \pm \eta)/\sqrt{2}$, the potential entries of $L_+$ satisfy
\[
V_{\mathrm{diag}}(x) = 3 f_1^2 + 3 f_2^2 - 1 = 2 - \frac{3}{2}s, \qquad V_{\mathrm{off}}(x) = 6 f_1 f_2 = \frac{3}{2}s.
\]
Hence $V_{\mathrm{sum}} = V_{\mathrm{diag}} + V_{\mathrm{off}} = 2$ and $V_{\mathrm{diff}} = V_{\mathrm{diag}} - V_{\mathrm{off}} = 2 - 3s$, decoupling $L_+$ on $H^2(\mathbb{R}; \mathbb{R}^2)$ into $L_{\mathrm{sum}} \oplus L_{\mathrm{diff}}$, where $L_{\mathrm{sum}} = -\frac{1}{2}\partial_x^2 + 2$ has purely continuous spectrum $[2, \infty)$.

Define $A_j = \frac{1}{\sqrt{2}}(\partial_x + j\tanh x)$ on domain $D(A_j) = H^1(\mathbb{R})$ ($j \in \{1, 2\}$). Because $\tanh x$ and $\mathrm{sech}^2 x$ are smooth and bounded, multiplication by $\tanh x$ preserves $H^1(\mathbb{R})$ and the graph norm $\|u\|_{L^2} + \|A_j u\|_{L^2}$ is equivalent to $\|u\|_{H^1}$, so $A_j$ is closed and densely defined with adjoint $A_j^* = \frac{1}{\sqrt{2}}(-\partial_x + j\tanh x)$ on $D(A_j^*) = H^1(\mathbb{R})$. Using $(\tanh x)' = s$ and $\tanh^2 x = 1 - s$, direct expansion on $D(A_j^* A_j) = D(A_j A_j^*) = H^2(\mathbb{R})$ gives the operator identities
\[
\begin{aligned}
A_2^* A_2 &= -\frac{1}{2}\partial_x^2 + 2 - 3s = L_{\mathrm{diff}}, \\
A_2 A_2^* &= -\frac{1}{2}\partial_x^2 + 2 - s = A_1^* A_1 + \frac{3}{2}, \\
A_1 A_1^* + \frac{3}{2} &= -\frac{1}{2}\partial_x^2 + 2 = L_{\mathrm{sum}}.
\end{aligned}
\]
Let us determine $\sigma(L_{\mathrm{diff}})$ completely. By standard supersymmetric isospectrality for the closed operator pair $(A_j, A_j^*)$ via polar decomposition [CKS95, Tes14], one has $\sigma(A_j^* A_j) \setminus \{0\} = \sigma(A_j A_j^*) \setminus \{0\}$ with identical point multiplicities via the intertwining map $A_j^*$ on eigenstates.
First, $\sigma(A_1 A_1^* + \frac{3}{2}) = \sigma(L_{\mathrm{sum}}) = [2, \infty)$ contains no eigenvalues, and $A_1 \psi = 0$ solves $\psi' = -(\tanh x)\psi$, whose general solution is proportional to $\mathrm{sech}\,x \in H^2(\mathbb{R})$. Thus $\sigma(A_1^* A_1 + \frac{3}{2}) = \{\frac{3}{2}\} \cup [2, \infty)$ with $\frac{3}{2}$ a simple eigenvalue spanned by $\psi_1(x) = \mathrm{sech}\,x$.

Second, transferring from $A_2 A_2^* = A_1^* A_1 + \frac{3}{2}$ to $L_{\mathrm{diff}} = A_2^* A_2$:
the kernel $A_2 \phi = 0$ solves $\phi' = -2(\tanh x)\phi$, whose unique family of solutions is proportional to $\phi_0(x) = \mathrm{sech}^2 x \in H^2(\mathbb{R})$. Therefore $0 \in \sigma_p(L_{\mathrm{diff}})$ is a simple eigenvalue with eigenfunction $\phi_0$, lifting via $U^T$ (up to overall $1/\sqrt{2}$ scaling) to $\Phi_0(x) = (\mathrm{sech}^2 x, -\mathrm{sech}^2 x)$ (matching $f_1' = -\frac{1}{2}\mathrm{sech}^2 x = -f_2'$).
Next, applying $A_2^*$ to the ground state $\mathrm{sech}\,x$ of $A_2 A_2^*$ produces
\[
\phi_1(x) := \frac{\sqrt{2}}{3} A_2^*(\mathrm{sech}\,x) = \tanh x\,\mathrm{sech}\,x \in H^2(\mathbb{R}),
\]
which satisfies $L_{\mathrm{diff}} \phi_1 = \frac{3}{2}\phi_1$ directly and lifts via $U^T$ (up to $1/\sqrt{2}$ scaling) to $\Phi_1(x) = (\tanh x\,\mathrm{sech}\,x, -\tanh x\,\mathrm{sech}\,x)$. Since $\phi_1(-x) = -\phi_1(x)$, one checks $(\mathcal{R}\Phi_1)(x) = (-\phi_1(-x), \phi_1(-x)) = +\Phi_1(x)$, so $\Phi_1 \in \mathcal{H}_+$ is exchange-even. By isospectrality, $\sigma(L_{\mathrm{diff}}) \setminus \{0\} = \sigma(A_2 A_2^*) \setminus \{0\} = \{\frac{3}{2}\} \cup [2, \infty)$ with $\frac{3}{2}$ simple and no other eigenvalues below $2$.

Finally, at the threshold energy $E = 2$, direct differentiation of $\phi_{\mathrm{res}}(x) := 2 - 3\,\mathrm{sech}^2 x$ shows $\phi_{\mathrm{res}}'' = 6 s (s - 2 t^2)$ and
\[
L_{\mathrm{diff}} \phi_{\mathrm{res}} = -\frac{1}{2}\phi_{\mathrm{res}}'' + (2 - 3s)\phi_{\mathrm{res}} = 2\,\phi_{\mathrm{res}},
\]
while $L_{\mathrm{sum}} (1) = 2 \cdot 1$. Since $\phi_{\mathrm{res}}(x) \to 2 \ne 0$ as $|x| \to \infty$, neither $\phi_{\mathrm{res}}$ nor the constant function $1$ lies in $L^2(\mathbb{R})$; both are bounded threshold resonances at the continuum edge $2$.
\end{proof}
```

# Weak-coupling asymptotics ($\beta \to 1^+$) {#sec.weak}

Throughout this section we set $d := \beta - 1 > 0$ and introduce the stretched spatial coordinate $t := \sqrt{2d}\,x$, denoting differentiation with respect to $t$ by a prime (so $\partial_x = \sqrt{2d}\,\partial_t$ and $\partial_x^2 = 2d\,\partial_t^2$). In coordinate $t$, the profile equations (1.1) become
$$u'' = u\left(v^2 - \frac{m}{d}\right), \qquad v'' = v\left(u^2 - \frac{m}{d}\right), \qquad S := u^2 + v^2, \qquad m := 1 - S. \tag{3.1}$$
Because $(u, v) \to (1, 0)$ as $t \to -\infty$ and $(0, 1)$ as $t \to +\infty$, $(u, v, u', v')$ decays exponentially to equilibrium as $|t| \to \infty$ by hyperbolicity ([ABCP15, Theorem 1.1]; notice that in the equation for $z := 1 - v$, nonlinear quadratic forcing $-(1 + 1/d)u^2$ acts at rate $e^{-2t}$ alongside the homogeneous mode $e^{-\sqrt{2/d}\,t}$).

## Self-contained $O(d)$ radial defect and angular bounds {#sec.weak_bounds}

```{=latex}
\begin{lemma}[Uniform $O(d)$ radial defect and exponential angular sandwich]\label{lem.od}
There exists $d_0 > 0$ (specifically $d_0 = 1/648$, with $d_0 \le 1/9$) such that for every $d \in (0, d_0]$, the stationary wall $(u, v)$ solving (3.1) satisfies:
\begin{enumerate}[label=(\arabic*)]
\item First integral: $u'(t)^2 + v'(t)^2 = \frac{m(t)^2}{2d} + u(t)^2 v(t)^2$ everywhere on $\mathbb{R}$, and $S'' = \frac{3}{2} S^2 p^2 - \frac{m(3S - 1)}{d}$, where $p := \frac{2uv}{S}$.
\item Uniform $O(d)$ defect bound: $S_{\min} := \inf_{t \in \mathbb{R}} S(t) \ge 1 - \frac{3}{2}d \ge \frac{2}{3}$ and $0 \le m(t) \le \frac{3}{2}d$ globally on $\mathbb{R}$.
\item Exponential angular sandwich: writing $(u, v) = \sqrt{S}(\cos\theta, \sin\theta)$ with $\theta : \mathbb{R} \to (0, \pi/2)$, $\theta'(t) > 0$, $p = \sin(2\theta)$, $h = \cos(2\theta)$, and $\tau(t) := \frac{1}{2}\ln\tan\theta(t)$, one has
\[
\frac{1}{2} S_{\min}^{3/2} \le \tau'(t) = \frac{\theta'(t)}{\sin(2\theta(t))} \le \frac{1}{2 S_{\min}} \qquad \forall t \in \mathbb{R}.
\]
In particular, $p(t) = \mathrm{sech}(2\tau(t)) \le \mathrm{sech}(t/2)$.
\item Uniform barrier for $w_d := m/d$: $0 \le w_d(t) \le B(t) := 2\,\mathrm{sech}^2(t/2)$ globally on $\mathbb{R}$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-od
label: PROVED
certificate: results/sympy_exact.txt
-->

```{=latex}
\begin{proof}
(1) Define $I(t) := u'^2 + v'^2 - \frac{m^2}{2d} - u^2 v^2$. Using (3.1), $I'(t) = 2 u' u'' + 2 v' v'' + \frac{m}{d} S' - 2 u u' v^2 - 2 u^2 v v' = 0$ identically. Since $(u, v, u', v') \to (0, 1, 0, 0)$ as $t \to +\infty$, $I(t) \equiv 0$, proving the first integral. Differentiating $S = u^2 + v^2$ twice and substituting $u'' = u(v^2 - m/d)$, $v'' = v(u^2 - m/d)$, and $u'^2 + v'^2 = \frac{m^2}{2d} + u^2 v^2$ gives $S'' = 6 u^2 v^2 - \frac{m}{d}(3S - 1) = \frac{3}{2} S^2 p^2 - \frac{m(3S - 1)}{d}$.

(2) First observe that $S(t) \le 1$ ($m(t) \ge 0$) globally: if $\sup_{\mathbb{R}} S > 1$, radially projecting $(u, v) \mapsto (\min(S, 1)/S)^{1/2}(u, v)$ preserves the asymptotic boundary values (1.2) while strictly reducing both the gradient density $\frac{S'^2}{4S} + S\theta'^2$ (on $\{S > 1\}$) and the potential density $\frac{(1-S)^2}{2d} + u^2 v^2$, contradicting energy minimality of $(u, v)$ in [ABCP15, Theorem 1.1]. Testing the same domain-wall energy against the smooth admissible comparison state $(u_0, v_0) = \bigl(\sqrt{(1 - \tanh t)/2}, \sqrt{(1 + \tanh t)/2}\bigr)$ (which satisfies $S_0 \equiv 1$, $m_0 \equiv 0$, $(u_0')^2 + (v_0')^2 = \frac{1}{4}\mathrm{sech}^2 t$, and $u_0^2 v_0^2 = \frac{1}{4}\mathrm{sech}^2 t$) bounds the wall energy as
\[
\int_{\mathbb{R}} \left[ \frac{S'^2}{4S} + S\theta'^2 + \frac{(1 - S)^2}{2d} + u^2 v^2 \right] dt \le \int_{\mathbb{R}} \frac{1}{2}\mathrm{sech}^2 t\,dt = 1.
\]
If $t_* \in \mathbb{R}$ attains $S_{\min} = S(t_*)$ (note $S(\pm\infty) = 1$, so if $S_{\min} < 1$ a minimum is attained at finite $t_*$), AM-GM on $[t_*, \infty)$ gives
\[
1 \ge \int_{t_*}^\infty \left(\frac{S'^2}{4S} + \frac{(1-S)^2}{2d}\right) dt \ge \frac{1}{\sqrt{2d}} \int_{S_{\min}}^1 \frac{1 - s}{\sqrt{s}}\,ds \ge \frac{1}{2\sqrt{2d}}(1 - S_{\min})^2
\]
whenever $S_{\min} > 0$, while $S_{\min} = 0$ would yield $\frac{4}{3\sqrt{2d}} \le 1$, impossible for $d < \frac{8}{9}$. Thus $S_{\min} > 0$ and $1 - S_{\min} \le (8d)^{1/4}$. For $0 < d \le d_0 = 1/648$, $(8d)^{1/4} \le \frac{1}{3}$, so $S_{\min} \ge \frac{2}{3}$ and $3S(t) - 1 \ge 1$ for all $t \in \mathbb{R}$. Evaluating $S''(t_*) \ge 0$ in (1) at the minimum $t_*$ of $S$ now yields
\[
\frac{m(t_*)}{d} \le \frac{m(t_*)}{d}\bigl(3S(t_*) - 1\bigr) \le \frac{3}{2} S(t_*)^2 p(t_*)^2 \le \frac{3}{2},
\]
so $0 \le m(t) \le m(t_*) \le \frac{3}{2}d$ and $S_{\min} \ge 1 - \frac{3}{2}d \ge 1 - \frac{1}{6} = \frac{5}{6} > \frac{2}{3}$.

(3) Since $u, v > 0$ and $u' < 0 < v'$, we have $S\theta' = u v' - v u' > 0$ globally. Moreover $(S\theta')' = u v'' - v u'' = u v(u^2 - v^2) = \frac{1}{2} S^2 \sin(2\theta)\cos(2\theta)$. By exchange symmetry $\theta(0) = \pi/4$, $\theta(-t) = \pi/2 - \theta(t)$, and $\theta(t) \in [\pi/4, \pi/2)$ on $t \ge 0$, so $\cos(2\theta) \le 0$ and $\sin(2\theta)\cos(2\theta)\theta' \le 0$ on $t \ge 0$. For any constant $c > 0$,
\[
\frac{d}{dt}\left[(S\theta')^2 - \frac{c}{4}\sin^2(2\theta)\right] = \bigl(S(t)^3 - c\bigr)\sin(2\theta)\cos(2\theta)\,\theta'.
\]
Taking $c = 1$ makes the derivative nonnegative on $[0, \infty)$ with zero limit as $t \to +\infty$, whence $(S\theta')^2 \le \frac{1}{4}\sin^2(2\theta)$ on $[0, \infty)$ and by even symmetry on $\mathbb{R}$; hence $\tau' = \theta'/\sin(2\theta) \le 1/(2S) \le 1/(2S_{\min})$. Taking $c = S_{\min}^3$ makes the derivative nonpositive on $[0, \infty)$ with zero limit at $+\infty$, whence $(S\theta')^2 \ge \frac{1}{4} S_{\min}^3 \sin^2(2\theta)$ and $\tau' \ge S_{\min}^{3/2}/(2S) \ge \frac{1}{2} S_{\min}^{3/2}$. Since $S_{\min} \ge 2/3$, $2\tau'(t) \ge (2/3)^{3/2} = \frac{2\sqrt{6}}{9} > \frac{1}{2}$, so $|2\tau(t)| \ge |t|/2$ (because $\tau(0) = 0$) and $p(t) = \mathrm{sech}(2\tau(t)) \le \mathrm{sech}(t/2)$.

(4) From $w_d = m/d = (1 - S)/d$, $m'' = -S''$ yields
\[
-d\,w_d'' + (3S - 1) w_d = \frac{3}{2} S^2 p^2 \le \frac{3}{2}\,\mathrm{sech}^2(t/2).
\]
Direct differentiation of $B(t) = 2\,\mathrm{sech}^2(t/2)$ gives $B'' = B - \frac{3}{4} B^2 \le B$. Since $3S - 1 \ge 1$ and $d \le 1/9$,
\[
(-d\partial_t^2 + (3S - 1)) B(t) \ge (1 - d) B(t) = 2(1 - d)\,\mathrm{sech}^2(t/2) \ge \frac{16}{9}\,\mathrm{sech}^2(t/2) > \frac{3}{2}\,\mathrm{sech}^2(t/2).
\]
Because $(B - w_d)(\pm\infty) = 0$, the elliptic maximum principle on $\mathbb{R}$ implies $0 \le w_d(t) \le B(t)$ for all $t \in \mathbb{R}$.
\end{proof}
```

## Exact quadratic form cancellation and convergence to $-1/5$ {#sec.weak_limit}

```{=latex}
\begin{lemma}[Quadratic-form $1/d$ cancellation and Sobolev convergence]\label{lem.qform}
For any smooth compactly supported scalar function $H \in C_c^\infty(\mathbb{R})$, define $\Phi(t) := H(t)(v(t), -u(t))$. Writing $q_{\mathrm{core}}(t) := 4 S \theta'^2 + S^2(1 - p^2) - S$, both algebraic identities below hold along every domain-wall solution of (3.1) (where $S > 0$ globally and the first-integral constant vanishes):
\[
\begin{aligned}
\left\langle \Phi, \left(\frac{L_+}{d} - 1\right)\Phi\right\rangle_{L^2(dt)} &= \int_{\mathbb{R}} \left[S H'^2 + \bigl(S^2(1 - 2 p^2) - S\bigr) H^2\right] dt, \\
q_{\mathrm{core}}(t) &= \frac{2 m^2}{d} - S m - \frac{S'^2}{S}.
\end{aligned}
\]
Furthermore, with $H(t) = \chi_R(t)\,h(t)$ for an even cutoff $\chi_R(t) = \chi(t/R)$ ($\chi \in C_c^\infty([-2, 2])$, $0 \le \chi \le 1$, $\chi|_{[-1,1]} \equiv 1$, $\|\chi'\|_\infty \le 2$),
\[
\left\langle \Phi_R, \left(\frac{L_+}{d} - 1\right)\Phi_R\right\rangle_{L^2(dt)} = \int_{\mathbb{R}} q_{\mathrm{core}}(t)\,\chi_R(t)^2 h(t)^2\,dt + \int_{\mathbb{R}} S(t)\,\chi_R'(t)^2 h(t)^2\,dt.
\]
Finally, as $d \to 0^+$, $\|w_d - \frac{3}{4} p^2\|_{L^2(\mathbb{R})} = O(d)$, $d\int_{\mathbb{R}} (w_d')^2\,dt = O(d)$, $p(t) \to \mathrm{sech}\,t$, and $h(t) \to -\tanh t$ uniformly on $\mathbb{R}$.
\end{lemma}
```

<!-- statement
id: lem-qform
label: PROVED
certificate: results/sympy_exact.txt
-->

```{=latex}
\begin{proof}
In the scaled variable $t$, $\frac{L_+}{d} - 1$ has kinetic term $-\partial_t^2$ and potential entries $P_{11} = \frac{2u^2 - m}{d} + v^2 - 1$, $P_{22} = \frac{2v^2 - m}{d} + u^2 - 1$, and $P_{12} = 2 u v(\frac{1}{d} + 1)$. Writing the quadratic form integrand of $\Phi = (H v, -H u)$ explicitly and subtracting the total derivative $\frac{d}{dt}(\frac{1}{2} H^2 S')$ (which integrates to zero for $H \in C_c^\infty$) cancels all $1/d$ terms identically via $u'^2 + v'^2 = \frac{m^2}{2d} + u^2 v^2$ and (3.1), leaving $S H'^2 + (S^2(1 - 2 p^2) - S) H^2$. Similarly, substituting $S^2 \theta'^2 = \frac{S m^2}{2d} + \frac{1}{4} S^3 p^2 - \frac{1}{4} S'^2$ into $q_{\mathrm{core}}$ yields $2 m^2 / d - S m - S'^2/S$ identically (both polynomial/rational identities are formalized in WeakCoupling.lean conditional on the field, nonzero-denominator, first-integral, and polar kinetic hypotheses, and checked symbolically by S6-S8b).

For $H = \chi_R h$, integrating by parts on $S h'^2 \chi_R^2$ gives
\[
\int_{\mathbb{R}} S (\chi_R' h + \chi_R h')^2\,dt = \int_{\mathbb{R}} S \chi_R'^2 h^2\,dt - \int_{\mathbb{R}} (S h')' \chi_R^2 h\,dt.
\]
Using $(S \theta')' = \frac{1}{2} S^2 p h$ and $h' = -2 p \theta'$, direct differentiation (SymPy S8) gives $-(S h')' = (4 S \theta'^2 + S^2 p^2) h$, so combining with $(S^2(1 - 2p^2) - S)\chi_R^2 h^2$ yields $\int q_{\mathrm{core}} \chi_R^2 h^2\,dt + \int S \chi_R'^2 h^2\,dt$. (The same identities extend by density from $C_c^\infty$ to $H^1(\mathbb{R})$.)

To pass to the limit $d \to 0^+$, recall from Lemma~\ref{lem.od} that $0 \le w_d \le 2\,\mathrm{sech}^2(t/2)$ and $p \le \mathrm{sech}(t/2)$. Testing $-d w_d'' + (3S - 1) w_d = \frac{3}{2} S^2 p^2$ against $w_d$ in $L^2(\mathbb{R})$ shows $d \int_{\mathbb{R}} (w_d')^2\,dt \le \frac{3}{2}\int_{\mathbb{R}} S^2 p^2 w_d\,dt \le C$, so $\|S'\|_{L^2} = d\|w_d'\|_{L^2} = O(\sqrt{d})$. Moreover, writing $3S - 1 = 2 - 3 d w_d$ and $e_d := w_d - \frac{3}{4} p^2$, one computes $-d e_d'' + 2 e_d = f_d$ where
\[
f_d := \frac{3}{2}(S^2 - 1) p^2 + 3 d w_d^2 + \frac{3}{4} d (p^2)''.
\]
Since $(p^2)' = 4 p h \theta'$ and $\theta'' = \frac{1}{2} S p h - \frac{S'}{S}\theta'$ with $p, \theta' = O(\mathrm{sech}(t/2))$ and $\|S'\|_{L^2} = O(\sqrt{d})$, we have $\|(p^2)''\|_{L^2(\mathbb{R})} = O(1)$, whence $\|f_d\|_{L^2(\mathbb{R})} = O(d)$. Testing $-d e_d'' + 2 e_d = f_d$ against $e_d$ gives $d \|e_d'\|_{L^2}^2 + 2 \|e_d\|_{L^2}^2 \le \|f_d\|_{L^2}\|e_d\|_{L^2}$, so $\|e_d\|_{L^2(\mathbb{R})} = O(d)$ and
\[
d \int_{\mathbb{R}} (w_d')^2\,dt \le 2 d \|e_d'\|_{L^2}^2 + \frac{9}{8} d \|(p^2)'\|_{L^2}^2 = O(d^2) + O(d) = O(d).
\]
Finally, by Lemma~\ref{lem.od}(2)-(3), $S_{\min} = 1 - O(d)$, so $\tau'(t) = \frac{1}{2} + O(d)$ uniformly on $\mathbb{R}$ for small $d > 0$. Since $\tau(0) = 0$, we have $|\tau(t) - \frac{t}{2}| \le C d |t|$ on $\mathbb{R}$; hence $\tau(t)$ converges uniformly to $t/2$ on every compact interval $[-M, M]$, while for $d$ small enough $|2\tau(t)| \ge |t|/2$ with $\tau(t)\,t \ge 0$ on $|t| \ge M$. Because $\mathrm{sech}$ and $\tanh$ are uniformly continuous on $\mathbb{R}$ with exponential decay or saturation as $|z| \to \infty$, splitting into $|t| \le M$ and $|t| > M$ gives $\sup_{t \in \mathbb{R}} |p(t) - \mathrm{sech}\,t| \to 0$ and $\sup_{t \in \mathbb{R}} |h(t) + \tanh t| \to 0$ as $d \to 0^+$.
\end{proof}
```

## Proof of Theorem 1.2: discrete shape-mode birth at $\beta \to 1^+$ {#sec.proof2}

```{=latex}
\begin{proof}[Proof of Theorem~\ref{thm.weak}]
Set $R_d := 1/d^2$ for $0 < d \le d_0$. Because $v(-t) = u(t)$, $h(-t) = -h(t)$, and $\chi_{R_d}(-t) = \chi_{R_d}(t)$, we have
\[
(\mathcal{R}\Phi_{R_d})(t) = \chi_{R_d}(-t)\,h(-t)\,\bigl(-u(-t), v(-t)\bigr) = \chi_{R_d}(t)\,h(t)\,\bigl(v(t), -u(t)\bigr) = +\Phi_{R_d}(t),
\]
so $\Phi_{R_d} \in H^1(\mathbb{R}; \mathbb{R}^2) \cap \mathcal{H}_+$ is orthogonal to $\ker L_+ = \mathrm{span}\{\Psi_0\} \subset \mathcal{H}_-$ by Lemma~\ref{lem.coop}. Next, by Lemma~\ref{lem.qform} and $S \le 1$, $h^2 \le 1$, $\mathrm{supp}(\chi_{R_d}') \subset [-2R_d, -R_d] \cup [R_d, 2R_d]$ with $|\chi_{R_d}'| \le 2/R_d$, the cutoff error satisfies
\[
0 \le \frac{1}{d}\int_{\mathbb{R}} S(t)\,\chi_{R_d}'(t)^2 h(t)^2\,dt \le \frac{1}{d}\cdot 2 R_d \cdot \left(\frac{2}{R_d}\right)^2 = \frac{8}{d R_d} = 8 d \longrightarrow 0 \qquad (d \to 0^+).
\]
For the core integral, divide $q_{\mathrm{core}} = 2 m^2 / d - S m - S'^2/S$ by $d$ and write $S' = -d w_d'$:
\[
\frac{q_{\mathrm{core}}(t)}{d} = 2 w_d(t)^2 - S(t) w_d(t) - d\,\frac{w_d'(t)^2}{S(t)}.
\]
By Lemma~\ref{lem.od}(2), $S \ge 2/3$, and by Lemma~\ref{lem.qform}, $0 \le d\int_{\mathbb{R}} \frac{(w_d')^2}{S} \chi_{R_d}^2 h^2\,dt \le \frac{3}{2} d \int_{\mathbb{R}} (w_d')^2\,dt = O(d) \to 0$. For the remaining core difference, set $W(t) := \frac{3}{4}\mathrm{sech}^2 t$. By the triangle inequality and Lemma~\ref{lem.qform},
\[
\|w_d - W\|_{L^2(\mathbb{R})} \le \left\|w_d - \frac{3}{4} p^2\right\|_{L^2(\mathbb{R})} + \frac{3}{4}\|p^2 - \mathrm{sech}^2 t\|_{L^2(\mathbb{R})} = O(d) + \frac{3}{4}\|p^2 - \mathrm{sech}^2 t\|_{L^2(\mathbb{R})}.
\]
Because $p(t)^2 \to \mathrm{sech}^2 t$ uniformly on every compact interval $[-M, M]$ while $p(t)^2 + \mathrm{sech}^2 t \le 2\,\mathrm{sech}^2(t/2) \in L^2(\mathbb{R})$ by Lemma~\ref{lem.od}(3), splitting the norm at $|t| = M$ shows $\|p^2 - \mathrm{sech}^2 t\|_{L^2} \to 0$, hence $\|w_d - W\|_{L^2(\mathbb{R})} \to 0$. Since $\|w_d + W\|_{L^2} \le 2\|B\|_{L^2} + \|W\|_{L^2}$ is uniformly bounded, Cauchy-Schwarz yields $\|w_d^2 - W^2\|_{L^1(\mathbb{R})} \le \|w_d - W\|_{L^2}\|w_d + W\|_{L^2} \to 0$, and similarly $\|S w_d - W\|_{L^1(\mathbb{R})} \le \|1 - S\|_{L^2}\|w_d\|_{L^2} + \|w_d - W\|_{L^1(\mathbb{R})} \to 0$ (using $0 \le 1 - S = d w_d \le d B$ in $L^2$ and $w_d - W \to 0$ in $L^1$ by Cauchy-Schwarz on $[-M, M]$ plus common tail bound $2B \in L^1$). Consequently, $(2w_d^2 - S w_d)\chi_{R_d}^2 h^2 - (2W^2 - W)\chi_{R_d}^2 h^2 \to 0$ in $L^1(\mathbb{R})$, while $(2W^2 - W)\chi_{R_d}^2 h^2 \to (2W^2 - W)\tanh^2 t$ pointwise with fixed dominating function $2W^2 + W \in L^1(\mathbb{R})$. Dominated convergence gives
\[
\begin{aligned}
\lim_{d \to 0^+} \frac{1}{d}\left\langle \Phi_{R_d}, \left(\frac{L_+}{d} - 1\right)\Phi_{R_d}\right\rangle_{L^2(dt)}
&= \int_{-\infty}^{\infty} \left(\frac{9}{8}\,\mathrm{sech}^4 t - \frac{3}{4}\,\mathrm{sech}^2 t\right)\tanh^2 t\,dt \\
&= \int_{-1}^{1} \left(\frac{9}{8}(1 - y^2) - \frac{3}{4}\right) y^2\,dy = -\frac{1}{5} < 0.
\end{aligned}
\]
Thus for all sufficiently small $d > 0$, $\langle \Phi_{R_d}, (L_+/d - 1)\Phi_{R_d}\rangle < 0$, i.e., $\langle \Phi_{R_d}, L_+ \Phi_{R_d}\rangle < d \|\Phi_{R_d}\|_{L^2}^2$. Under the change of variables $t = \sqrt{2d}\,x$ ($dx = dt/\sqrt{2d}$ and $-\frac{1}{2}\partial_x^2 = -d\,\partial_t^2$), $\langle \Phi, L_+ \Phi\rangle_{L^2(dx)} = \frac{1}{\sqrt{2d}}\langle \Phi, L_+ \Phi\rangle_{L^2(dt)}$ and $\|\Phi\|_{L^2(dx)}^2 = \frac{1}{\sqrt{2d}}\|\Phi\|_{L^2(dt)}^2$, leaving the Rayleigh quotient invariant and preserving strict inequality.

To establish the $d^3/100$ gap bound, set $E_1(\beta) := \inf \sigma(L_+|_{\mathcal{H}_+})$ (note that $\mathcal{H}_+$ reduces $L_+$ and $\sigma_{\mathrm{ess}}(L_+|_{\mathcal{H}_+}) = [d, \infty)$ for $d \le 2$ since $\mathcal{R}$ acts symmetrically on the two asymptotic ends), and replace $\chi_{R_d}$ with the smooth $H^1(\mathbb{R})$ cutoff $\tilde{\eta}_a(t) := \exp(-a d\sqrt{1 + t^2})$ for any fixed $a \in (0, 1/5)$ (notice $\Phi_{\tilde{\eta}_a} \in H^1 \cap \mathcal{H}_+$ since $\tilde{\eta}_a$ is even). Because $|\tilde{\eta}_a'(t)| \le a d\,\tilde{\eta}_a(t)$, $S h^2 \le 1$, and $S h^2 \to 1$ as $|t| \to \infty$ with $1 - S h^2 \in L^1(\mathbb{R})$ uniformly for $d \le d_0$, Lemma~\ref{lem.qform} gives
\[
\begin{aligned}
\|\Phi_{\tilde{\eta}_a}\|_{L^2(dt)}^2 &= \int_{\mathbb{R}} S h^2 e^{-2ad\sqrt{1+t^2}}\,dt = \frac{1}{a d}(1 + o(1)), \\
\frac{1}{d}\int_{\mathbb{R}} S (\tilde{\eta}_a')^2 h^2\,dt &\le a^2 d \|\Phi_{\tilde{\eta}_a}\|_{L^2(dt)}^2 = a(1 + o(1)).
\end{aligned}
\]
And on the core, $(2w_d^2 - S w_d)\tilde{\eta}_a^2 h^2 \to (2W^2 - W)\tanh^2 t$ in $L^1(\mathbb{R})$ with integral $-1/5$ (while $d \int \frac{w_d'^2}{S}\tilde{\eta}_a^2 h^2\,dt = O(d) \to 0$). Hence
\[
\frac{1}{d}\left\langle \Phi_{\tilde{\eta}_a}, \left(\frac{L_+}{d} - 1\right)\Phi_{\tilde{\eta}_a}\right\rangle_{L^2(dt)} \le -\frac{1}{5} + a + o(1).
\]
Multiplying by $d / \|\Phi_{\tilde{\eta}_a}\|_{L^2(dt)}^2 = a d^2(1 + o(1))$ (identical after rescaling to $L^2(dx)$ by Rayleigh quotient invariance) shows
\[
\frac{E_1(1 + d)}{d} - 1 \le \frac{\langle \Phi_{\tilde{\eta}_a}, (L_+/d - 1)\Phi_{\tilde{\eta}_a}\rangle_{L^2(dt)}}{\|\Phi_{\tilde{\eta}_a}\|_{L^2(dt)}^2} \le a d^2\left(-\frac{1}{5} + a + o(1)\right).
\]
Choosing $a = \frac{1}{10}$ yields $\liminf_{d \to 0^+} (d - E_1(1+d))/d^3 \ge \frac{1}{100}$. By the Rayleigh-Ritz principle [Tes14, Chapter 4], $E_1(\beta) = \inf \sigma(L_+|_{\mathcal{H}_+}) < d = \beta - 1$ is a discrete eigenvalue of $L_+|_{\mathcal{H}_+}$, and Lemma~\ref{lem.coop} gives $E_1(\beta) > 0$.
\end{proof}
```

# Formalization, interval certificates, and numerical continuation {#sec.verify}

Core algebraic and rational identities used in Theorems 1.1 and 1.2 are formalized independently in Lean 4.36.0 (standalone proof modules BecDomainWall.lean and BecDomainWall/*.lean in directory lean with zero Mathlib dependency, zero sorry in the implementation, zero custom axioms, checked with the external leanchecker kernel verifier) over an explicit ordered-field structure FieldOps R in the Challenge specification (5 theorem statements in Challenge.lean, validated against the implementation by lean-challenge-check, conditional on supplied field axioms, derivatives, nonzero denominators, and the first-integral/polar identities):

1. Three exact-solvability theorems verify the $\beta = 3$ profile polynomial residuals, sum/difference matrix decoupling, two-step Darboux differential-algebra identities $A_2^* A_2 = L_{\mathrm{diff}}$, $A_2 A_2^* = A_1^* A_1 + \frac{3}{2}$, $A_1 A_1^* + \frac{3}{2} = L_{\mathrm{sum}}$, zero mode $E_0 = 0$, shape mode $E_1 = \frac{3}{2}$, and threshold resonance $E = 2$ (expressed via an arbitrary scale parameter matching $\mathrm{sech}\,x$).
2. A quadratic-form cancellation theorem verifies the weak-coupling $S''$ identity, the $1/d$ cancellation identity for $\Phi = H(v, -u)$, the polar normalization $p^2 + h^2 = 1$, and $q_{\mathrm{core}} = 2m^2/d - Sm - S'^2/S$, conditional on nonzero $d, S$, the first integral, and the polar kinetic relation.
3. A rational-integral theorem verifies the polynomial derivative of $\frac{1}{8}y^3 - \frac{9}{40}y^5$ and evaluates its definite endpoint difference $-\frac{1}{5} < 0$.

Calculus differentiation/integration bridges, Sobolev $H^1$/$H^2$ operator domains, polar spectral equivalence, cooperative positivity, maximum-principle bounds, dominated convergence, and the Rayleigh-Ritz theorem reside in Sections 2 and 3.

Symbolic checks in code/verify\_bec\_wall.py (SymPy S1-S9 including the S8b $q_{\mathrm{core}}$ rewrite, parameter scan B1-B4 across $d \in [10^{-6}, 2]$, 50-digit mpmath tanh-sinh quadrature M1 showing discrepancy $|I_{\mathrm{wc}} + \frac{1}{5}| = 3.341 \times 10^{-52}$, and working-precision two-stage finite-end Robin boundary-value solves at discrete sample points $\beta \in [1.01, 10]$ with domain-truncation differences $|E(T=28) - E(T=38)| < 2 \times 10^{-14}$ at $\beta \in \{1.05, 2, 3\}$ and $|E(T=34) - E(T=44)| = 4.6 \times 10^{-12}$ at $\beta = 10$) cross-check the analytic identities and illustrate sampled eigenvalues in Figure 2. Table 1 records representative discrete sample eigenvalues (these finite-end working-precision BVP samples establish neither continuity across all $\beta$ nor global uniqueness, lowest-index ordering, or absence of crossings outside the proved asymptotic regime).

![Uniform O(d) convergence, barrier, core quotient, and discrete shape-mode sample branch E(beta).](figures/fig2_weak_coupling_and_branch.pdf){#fig:weak width=100%}

<!-- audio-description
Two-panel figure for weak-coupling asymptotics and sampled numerical continuation. Panel (a) plots the sampled radial defect profiles w_d(t) = (1 - S(t))/d at d = 0.20, 0.05, and 0.01 against scaled coordinate t, showing the sampled curves moving toward the limiting sech^2 curve (3/4) sech^2 t everywhere below the uniform dotted barrier 2 sech^2(t/2); an upper inset plots the sampled core quotient Q_core/d rising monotonically across the plotted samples from -0.264 at d = 0.20 toward -1/5 = -0.200 as d -> 0+. Panel (b) plots sampled numerical discrete eigenvalues E_1(beta) across beta in [1.01, 10] strictly below the dashed continuum edge min(2, beta - 1), passing through the exact benchmark point (3, 3/2) and entering a shaded illustrative small-d sample window near beta = 1+ (Theorem 1.2 guarantees subedge existence for sufficiently small beta - 1 > 0 without specifying a quantitative threshold radius).
-->

Table 1 summarizes the sampled discrete eigenvalues and continuum gaps across $\beta \in [1.01, 10]$ displayed in Figure 2(b).

| $\beta$ | $E_1(\beta)$ | Edge $\min(2, \beta-1)$ | Gap $\min(2, \beta-1) - E_1$ |
|:-------:|:------------:|:---------------------------------:|:-----------------------------------:|
| $1.01$  | $0.009999753515$ | $0.01$ | $2.464854 \times 10^{-7}$ |
| $1.05$  | $0.049970806195$ | $0.05$ | $2.919381 \times 10^{-5}$ |
| $1.10$  | $0.099780758764$ | $0.10$ | $2.192412 \times 10^{-4}$ |
| $1.50$  | $0.482074357028$ | $0.50$ | $1.792564 \times 10^{-2}$ |
| $2.00$  | $0.903220663852$ | $1.00$ | $9.677934 \times 10^{-2}$ |
| $3.00$  | $1.500000000000$ | $2.00$ | $5.000000 \times 10^{-1}$ |
| $4.00$  | $1.682349176906$ | $2.00$ | $3.176508 \times 10^{-1}$ |
| $6.00$  | $1.719028571755$ | $2.00$ | $2.809714 \times 10^{-1}$ |
| $10.00$ | $1.708355300608$ | $2.00$ | $2.916447 \times 10^{-1}$ |

: Discrete exchange-even shape-mode eigenvalue $E_1(\beta)$ of $L_+$ from working-precision two-stage boundary-value continuation in scaled $t = \sqrt{2(\beta - 1)}\,x$ coordinates at sampled couplings in $[1.01, 10]$, matching $E_1(3) = 3/2$ to 12 digits.

Notice numerically that at small $d = \beta - 1$, the observed gap $d - E_1(\beta)$ is consistent with $\sim d^3 / 4$, strictly deeper than the rigorous asymptotic lower bound $d^3/100$ from Theorem 1.2. In addition, the standalone zero-libm C99 certifier (code/cert\_bec\_wall.c, compiled with strict IEEE-754 flags without FMA or hardware square-root instructions, byte-identical across -O0, -O2, UBSan, and UBSan+ASan with 4/4 sabotage mutant rejections) encloses $I_{\mathrm{wc}} \in [-0.2017102701, -0.1982922959]$ via outward SSE MXCSR rounding, verifies $\beta = 3$ exact sample residuals, and checks the algebraic barrier and cutoff arithmetic inequalities.

# Concluding remarks {#sec.concluding}

We have determined the complete discrete spectrum $\{0, \frac{3}{2}\}$ and edge threshold resonances at $2$ of the linearized domain-wall amplitude Hessian $L_+$ at the solvable coupling $\beta = 3$ via two-step closed-operator Darboux factorization, and proved using uniform radial-defect and angular bounds together with a Rayleigh-Ritz cancellation argument that $L_+$ admits a positive exchange-even discrete shape mode $0 < E_1(\beta) < \beta - 1$ with asymptotic gap $\liminf_{d \to 0^+}(d - E_1(1 + d))/d^3 \ge \frac{1}{100}$ as $d = \beta - 1 \to 0^+$. These results apply to the unweighted self-adjoint amplitude Hessian $L_+$ on $\mathbb{R}$ around the monotone symmetric domain wall; whether global branch uniqueness, monotonicity, or absence of crossings holds across intermediate couplings $\beta > 1$ outside the exact $\beta = 3$ and asymptotic $\beta \to 1^+$ regimes, as well as the full Bogoliubov-de Gennes linearization $\mathcal{J}\mathcal{L}$, lies outside the scope of the present analysis.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/bec-domain-wall-weak-coupling-shape-mode (DOI: 10.5281/zenodo.25798696). Running verify.sh executes non-destructive verification of the SymPy symbolic suite, parameter scan, 50-digit mpmath and FD/BVP cross-checks, zero-libm C99 compilation and parity/sabotage checks, and SHA-256 verification against results/SHA256SUMS. Inside directory lean, running lake build, lake env leanchecker BecDomainWall, and lake env lean AxiomsCheck.lean replays the Lean 4.36.0 proof modules with zero sorry in BecDomainWall and only standard axioms.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Stan Alama, Lia Bronsard, Andres Contreras, and Dmitry E. Pelinovsky, whose existence, monotonicity, and spectral groundwork in *Domain walls in the coupled Gross-Pitaevskii equations*, Arch. Ration. Mech. Anal. 215 (2015) [ABCP15], together with the monotone uniqueness analysis of Amandine Aftalion and Christos Sourdis [AS17], is the starting point of the spectral and weak-coupling analysis developed here.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.references .unnumbered}

**[ABCP15]** S. Alama, L. Bronsard, A. Contreras, and D. E. Pelinovsky, *Domain walls in the coupled Gross-Pitaevskii equations*, Arch. Ration. Mech. Anal. **215** (2015), no. 2, 579-610, arXiv:1309.1222, doi:10.1007/s00205-014-0789-y.

**[AS17]** A. Aftalion and C. Sourdis, *Interface layer of a two-component Bose-Einstein condensate*, Commun. Contemp. Math. **19** (2017), no. 5, 1650052, arXiv:1509.08328, doi:10.1142/S0219199716500528.

**[CH01]** S. Coen and M. Haelterman, *Domain Wall Solitons in Binary Mixtures of Bose-Einstein Condensates*, Phys. Rev. Lett. **87** (2001), 140401, doi:10.1103/PhysRevLett.87.140401.

**[CKS95]** F. Cooper, A. Khare, and U. Sukhatme, *Supersymmetry and quantum mechanics*, Phys. Rept. **251** (1995), no. 5-6, 267-385, doi:10.1016/0370-1573(94)00080-M.

**[CPP18]** A. Contreras, D. E. Pelinovsky, and M. Plum, *Orbital Stability of Domain Walls in Coupled Gross-Pitaevskii Systems*, SIAM J. Math. Anal. **50** (2018), no. 1, 810-833, arXiv:1702.00701, doi:10.1137/17M1114892.

**[DMZ11]** N. Dror, B. A. Malomed, and J. Zeng, *Domain walls and vortices in linearly coupled systems*, Phys. Rev. E **84** (2011), no. 4, 046602, arXiv:1109.3509, doi:10.1103/PhysRevE.84.046602.

**[MNT90]** B. A. Malomed, A. A. Nepomnyashchy, and M. I. Tribelsky, *Domain boundaries in convection patterns*, Phys. Rev. A **42** (1990), 7244-7263, doi:10.1103/PhysRevA.42.7244.

**[Sou18]** C. Sourdis, *Weak separation limit of a two-component Bose-Einstein condensate*, Electron. J. Differ. Equ. **2018** (2018), no. 40, 1-12, arXiv:1611.04470.

**[Tes14]** G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics, vol. 157, American Mathematical Society, Providence, RI, 2014.
