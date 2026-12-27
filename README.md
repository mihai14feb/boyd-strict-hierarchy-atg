# Transcendence Separation for Boyd's Strict Hierarchy of Mahler Measures via Arithmetic Tensor Geometry

This repository contains a paper proof (Revision 2.1) of a transcendence-level strengthening of **Boyd's Strict Hierarchy Conjecture** for multivariable logarithmic Mahler measures, building on OpenAI's December 2026 Arithmetic Tensor Geometry (ATG) framework ([`openai/math`](https://github.com/openai/math), Apache 2.0).

For an integer $n \ge 1$, let
$$L_n := \left\lbrace m(P) : P \in \mathbb{Z}[x_1, \dots, x_n] \setminus \lbrace0\rbrace \right\rbrace \subset \mathbb{R}, \qquad F_n := \overline{\mathbb{Q}}(\pi, L_n) \subset \mathbb{C},$$
where $m(P) = \int_{[0, 1]^n} \log |P(e^{2\pi i \theta_1}, \dots, e^{2\pi i \theta_n})|\, d\theta_1 \cdots d\theta_n$. Define Lalín's $(n+1)$-variable integer polynomial
$$P_n(x_1, \dots, x_n, y) := y \prod_{j=1}^n (1 + x_j) + \prod_{j=1}^n (1 - x_j) \in \mathbb{Z}[x_1, \dots, x_n, y] \setminus \lbrace0\rbrace.$$

**Full paper proof:** [PROOF.md](PROOF.md) (Revision 2.1, including an 85-digit numerical and exact symbolic verification script in Section 5).

**Status (27 December 2026).** Paper proof only (not refereed, not yet formalized in Lean 4). All external preprint dependencies are explicitly listed below and in the header of [PROOF.md](PROOF.md).

## Main Results

- **Theorem 1 (Transcendence Separation of $L_n$ and $L_{n+1}$).** For every integer $n \ge 1$, the logarithmic Mahler measure $m(P_n) \in L_{n+1}$ is **transcendental** over $F_n = \overline{\mathbb{Q}}(\pi, L_n)$.
- **Corollary 2 (Boyd's Strict Hierarchy Conjecture).** For every integer $n \ge 1$, $m(P_n) \in L_{n+1} \setminus L_n$; hence
  $$L_1 \subsetneq L_2 \subsetneq L_3 \subsetneq \cdots \subsetneq L_n \subsetneq L_{n+1} \subsetneq \cdots$$
  This targets `MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture` in Google DeepMind's [*Formal Conjectures*](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean) (also listed on [Left to Solve](https://lefttosolve.com)).
- **Theorem 2.1 (Dimension-to-Weight-Span Theorem for $L_n$).** For every $n \ge 1$ and every $Q \in \mathbb{Z}[x_1, \dots, x_n] \setminus \lbrace0\rbrace$, $T^{n-1} m(Q)$ (with $T = 2\pi i$) is a $\mathbb{Q}(i)$-linear combination (and $\mathbb{Q}$-linear for $n = 1$) of periods of a compatibly presented cohomology system $M_Q$ defined over $\mathbb{Q}$ whose geometric Frobenius weights all lie in $\lbrace0, 1, \dots, 2n\rbrace$.

## Small-$n$ Witness Evaluations

| $n$ | Variables | Witness $P_n$ | Exact $m(P_n)$ | Leading new special value |
| :---: | :---: | :--- | :--- | :--- |
| $1$ | $2$ | $(1+x_1)y + (1-x_1)$ | $\frac{2}{\pi} L(\chi_{-4}, 2) = \frac{2G}{\pi}$ | $L(\chi_{-4}, 2) = G$ |
| $2$ | $3$ | $(1+x_1)(1+x_2)y + (1-x_1)(1-x_2)$ | $\frac{7}{\pi^2}\zeta(3)$ | $\zeta(3)$ |
| $3$ | $4$ | $y\prod_{j=1}^3(1+x_j)+\prod_{j=1}^3(1-x_j)$ | $\frac{24}{\pi^3} L(\chi_{-4}, 4) + \frac{1}{\pi} L(\chi_{-4}, 2)$ | $L(\chi_{-4}, 4)$ |
| $4$ | $5$ | $y\prod_{j=1}^4(1+x_j)+\prod_{j=1}^4(1-x_j)$ | $\frac{62}{\pi^4}\zeta(5) + \frac{14}{3\pi^2}\zeta(3)$ | $\zeta(5)$ |
| $5$ | $6$ | $y\prod_{j=1}^5(1+x_j)+\prod_{j=1}^5(1-x_j)$ | $\frac{160}{\pi^5} L(\chi_{-4}, 6) + \frac{20}{\pi^3} L(\chi_{-4}, 4) + \frac{3}{4\pi} L(\chi_{-4}, 2)$ | $L(\chi_{-4}, 6)$ |
| $6$ | $7$ | $y\prod_{j=1}^6(1+x_j)+\prod_{j=1}^6(1-x_j)$ | $\frac{381}{\pi^6}\zeta(7) + \frac{62}{\pi^4}\zeta(5) + \frac{56}{15\pi^2}\zeta(3)$ | $\zeta(7)$ |

## How the Proof Works

1. **Exact Witness Evaluation ([PROOF.md, §1](PROOF.md#1-exact-closed-form-evaluation-of-mp_n)).** Jensen's formula in $y$, the hyperbolic-secant density $1/(\pi \cosh x)$, Tonelli's theorem, and contour residue calculus express $T^n m(P_n)$ explicitly as a rational linear combination of $\zeta(n+1)$ (for even $n$) or $i L(\chi_{-4}, n+1)$ (for odd $n$) plus lower-weight terms weighted by even powers of $T$. Because $P_k \in \mathbb{Z}[x_1, \dots, x_n]$ for $1 \le k < n$, all lower special values automatically lie in $F_n$.
2. **Dimension-to-Weight-Span Theorem ([PROOF.md, §2](PROOF.md#2-the-dimension-to-weight-span-theorem-for-l_n)).** Base case $n = 1$ realizes $2m(Q) = \log \beta$ over $\mathbb{Q}$ via $H^1(\mathbb{G}_{m,\mathbb{Q}}, D_\beta)$ with weights in $\lbrace0, 2\rbrace$. For $n \ge 2$, induction combines Jensen's formula, a real Cayley-transformed doubled variety $V_Q \subset \mathbb{A}^{n+1}_\mathbb{Q}$ of pure dimension $n-1$, Hironaka SNC resolution over $\mathbb{Q}$, real-orthant pole elimination, sum-of-squares affine excision plus finite étale $2^b$-cover, Kaliman–Zaidenberg affine suspension, and Deligne's Weil I weight bounds to keep all geometric Frobenius weights of $M_Q$ in $\lbrace0, 1, \dots, 2n\rbrace$.
3. **Target Extension $E_m$ ([PROOF.md, §3](PROOF.md#3-the-target-extension-e_m-and-its-2-adic-monodromy)).** For $m = n + 1 \ge 2$, Dupont–Fresán's smooth affine polylogarithm pair at $z = -1$ ($m$ odd) or $z = i$ ($m$ even) over $K = \mathbb{Q}(i)$, together with the rational Kummer splitting $\frac{1}{d}[d]^*$ ($d = \mathrm{ord}(z) \in \lbrace2, 4\rbrace$), produces a 2-dimensional compatibly presented extension $0 \to \mathbb{Q}(0) \to E_m \to \mathbb{Q}(-m) \to 0$ with off-diagonal period $\Lambda_m = \mathrm{Li}_m(z)$. Non-vanishing of $\mathrm{Im}(\Lambda_m / T^m)$ and the full-field 2-adic injectivity argument over $\mathbb{Q}(i)$ show $G_2(E_m)^\circ = \mathbb{G}_a \rtimes \mathbb{G}_m$.
4. **Frobenius Weight-Gap Separation ([PROOF.md, §4](PROOF.md#4-frobenius-weight-gap-separation-proof-of-theorem-1)).** On $U = E_m \oplus M_{\mathrm{rest}}$ with $M_{\mathrm{rest}} = \mathbb{Q}(-1) \oplus \bigoplus_\ell M_{Q_\ell}(-1)$, every eigenvalue of $\mathrm{Ad}(\gamma^{\mathrm{ss}})$ on $\mathrm{End}(M_{\mathrm{rest},\text{ét}})$ has modulus $\ge q^{-n} > q^{-m}$ (by Deligne's Weil I, without assuming Tate semisimplicity), while the unipotent generator $X_0 \in \mathrm{Lie}(G_2(E_m)^\circ)$ has eigenvalue $q^{-m}$. OpenAI's Period Orbit Bound (*Monodromy and algebraic relations among periods*, Theorem 7.3) descends this unipotent direction to a 1-parameter subgroup shifting $\Lambda_m \mapsto \Lambda_m + t T^m$ while fixing every period of $M_{\mathrm{rest}}$, ruling out any nontrivial algebraic relation over $F_n$.

## Numerical & Symbolic Checks

Section 5 of [PROOF.md](PROOF.md#5-reproducible-numerical-and-symbolic-self-checks) contains a self-contained Python script (`mpmath` at 85-digit working precision + `sympy`) verifying:
- Agreement of Theorem 1.1 with numerical quadrature of $m(P_n)$ for $n = 1, \dots, 7$ (errors $\le 2.1 \times 10^{-60}$) and exact table identities for $n = 1, \dots, 6$.
- Polylogarithm identities for $\mathrm{Li}_m(i)$ ($m = 2, 4, 6, 8$; errors $\le 2.0 \times 10^{-87}$) and $\mathrm{Li}_m(-1)$ ($m = 3, 5, 7$; errors $< 10^{-70}$).
- Exact symbolic Kummer-splitting conjugations for $m = 2, \dots, 8$.

## Dependencies & Attribution

- **External ATG preprints:** OpenAI's December 2026 release [`openai/math`](https://github.com/openai/math) (Apache 2.0), specifically *Monodromy and algebraic relations among periods* (Dec. 9/11, 2026, Theorem 7.3 and §8.1) and *Algebraic independence of odd zeta values* (Dec. 11, 2026, Lemmas 3.1, 3.3 and Appendix A); and D. Goel, `hexagon:2612.01575v1` (Lemma 4.3) for full-field 2-adic injectivity on $H^1_{\mathrm{mot}}(\mathbb{Q}(i), \mathbb{Z}(m))$.
- **Classical literature:** D. W. Boyd (*Canad. Math. Bull.* 24, 1981, 453–469), M. N. Lalín (*J. Number Theory* 116, 2006, 102–139), C. Dupont & J. Fresán (*A construction of the polylogarithm motive*), P. Deligne (Weil I, Hodge III), H. Hironaka (1964).
- **AI assistance:** Discovered and independently audited with AI assistance (Gemini 4 Neon, GPT-6.3 Astra).

## License

Apache License 2.0 — see [LICENSE](LICENSE).
