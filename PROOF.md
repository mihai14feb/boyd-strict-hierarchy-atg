# Transcendence separation for the strict hierarchy of Mahler measures via arithmetic tensor geometry

*Revision 2.1, 27 December 2026 (incorporating independent mathematical audit by Astra). This argument uses the preprint results specified below as external inputs. No formal verification or priority determination is claimed yet. The numerical tests in §5 have a limited, explicitly stated scope.*

> [!IMPORTANT]
> **External results and attribution**
> - **ATG Engine:** Our proof invokes OpenAI's December 2026 Arithmetic Tensor Geometry (ATG) release (`github.com/openai/math`, Apache 2.0):
>   1. **Period Orbit Bound** (*Monodromy and algebraic relations among periods*, Dec. 9/11, 2026, Theorem 7.3 and §8.1): for any compatibly presented cohomology system <i>U</i> over a number field, the identity component $`G_2(U)^\circ`$ of the Zariski closure of the 2-adic Galois image descends to a connected ℚ-algebraic group <i>G</i> in Betti coordinates, and every $`\overline{\mathbb{Q}}`$-polynomial relation satisfied by the period matrix $`c_U^{-1}`$ holds on the entire left orbit $`G(\mathbb{C}) c_U^{-1}`$.
>   2. **Integral étale realization & reduction compatibility** (*Algebraic independence of odd zeta values*, Dec. 11, 2026, Lemma 3.1 & Appendix A), paired with the full-field finite-generation / 2-adic injectivity argument over <i>F</i><sub>0</sub> = ℚ(<i>i</i>) for $`H^1_{\mathrm{mot}}(F_0, \mathbb{Z}(m))`$, <i>m</i> ≥ 2 (cf. D. Goel, `hexagon:2612.01575v1`, Lemma 4.3; Friedlander–Suslin 2002, Theorem 13.6; Borel 1974, Prop. 12.2; Voevodsky's Bloch–Kato isomorphism).
> - **Classical Inputs:** Dupont–Fresán (*A construction of the polylogarithm motive*, §§1, 3, eq. (1.2)), Deligne's Weil I (1974) / Mixed Hodge Theory (Hodge III, 1974), Hironaka's embedded resolution of singularities in characteristic zero (1964; Kollár 2007, Theorem 3.35), Łojasiewicz triangulation, and the Kaliman–Zaidenberg affine suspension (*Algebraic independence of odd zeta values*, Lemma 3.3).
> - **Attribution:** The all-level strict inclusion statement $`L_n \subsetneq L_{n+1}`$ (<i>n</i> ≥ 1) is formalized as `MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture` in Google DeepMind's *Formal Conjectures*, inspired by D. W. Boyd (*Canad. Math. Bull.* 24, 1981, 453–469, where §3 treats closedness of $`L_\infty`$ and §6 discusses related dimension questions). The $`(n+1)`$-variable witness family <i>P</i><sub><i>n</i></sub> and its closed-form evaluations are due to M. N. Lalín (*J. Number Theory* 116, 2006, 102–139); the main results proved here are the Dimension-to-Weight-Span Theorem (Theorem 2.1) and the transcendence separation of $`m(P_n)`$ over $`\overline{\mathbb{Q}}(\pi, L_n)`$ (Theorem 1).

---

## 0. Main Results

For an integer <i>n</i> ≥ 1 and a nonzero polynomial $`P \in \mathbb{C}[x_1, \dots, x_n] \setminus \lbrace0\rbrace`$, the **logarithmic Mahler measure** of <i>P</i> is
```math
m(P) := \int_{[0, 1]^n} \log \left|P(e^{2\pi i \theta_1}, \dots, e^{2\pi i \theta_n})\right| \, d\theta_1 \cdots d\theta_n \in \mathbb{R}.
```
Let
```math
L_n := \left\lbrace m(P) : P \in \mathbb{Z}[x_1, \dots, x_n] \setminus \lbrace0\rbrace \right\rbrace \subset \mathbb{R}, \qquad F_n := \overline{\mathbb{Q}}(\pi, L_n) \subset \mathbb{C}.
```
Viewing $`\mathbb{Z}[x_1, \dots, x_n] \hookrightarrow \mathbb{Z}[x_1, \dots, x_{n+1}]`$ gives $`L_n \subseteq L_{n+1}`$ for every <i>n</i> ≥ 1. Write $`T := 2\pi i`$.

For each integer <i>n</i> ≥ 1, define the $`(n+1)`$-variable integer polynomial
```math
P_n(x_1, \dots, x_n, y) := y \prod_{j=1}^n (1 + x_j) + \prod_{j=1}^n (1 - x_j) \in \mathbb{Z}[x_1, \dots, x_n, y] \setminus \lbrace0\rbrace.
```

> **Theorem 1 (Transcendence Separation of <i>L</i><sub><i>n</i></sub> and $`L_{n+1}`$).**
> For every integer <i>n</i> ≥ 1, the logarithmic Mahler measure $`m(P_n) \in L_{n+1}`$ is **transcendental** over the field $`F_n = \overline{\mathbb{Q}}(\pi, L_n)`$.

> **Corollary 2 (Boyd's Strict Hierarchy Conjecture; Formal Conjectures `boyd_mahler_measure_strict_hierarchy_conjecture`).**
> For every integer <i>n</i> ≥ 1, $`m(P_n) \in L_{n+1} \setminus L_n`$; hence $`L_n \subsetneq L_{n+1}`$.

### Architecture of the Proof

1. **Exact Closed-Form Witness Evaluation (Section 1, Theorem 1.1).** By Jensen's formula in <i>y</i>, $`m(P_n) = \frac{1}{2}\mathbb{E}[|X_1 + \dots + X_n|]`$ where $`X_j = \log|\tan(\theta_j/2)|`$ are i.i.d. hyperbolic-secant variables. Tonelli's theorem and contour residue calculus yield exact closed forms for all <i>n</i> ≥ 1:
   - For <i>n</i> even: $`T^n m(P_n) = \tilde{c}_{n,0}\,\zeta(n+1) + \sum_{j=1}^{n/2 - 1} \tilde{c}_{n,j}\,T^{2j}\zeta(n+1-2j)`$ with $`\tilde{c}_{n,0} = (-1)^{n/2} 2^{n-1} n(2^{n+1}-1) \ne 0`$.
   - For <i>n</i> odd: $`T^n m(P_n) = \tilde{d}_{n,0}\, i L(\chi_{-4}, n+1) + \sum_{j=1}^{(n-1)/2} \tilde{d}_{n,j}\,T^{2j}\, i L(\chi_{-4}, n+1-2j)`$ with $`\tilde{d}_{n,0} = (-1)^{(n-1)/2} n \cdot 4^n \ne 0`$.
   In particular, because $`P_k \in \mathbb{Z}[x_1, \dots, x_n]`$ for every 1 ≤ <i>k</i> < <i>n</i>, triangular induction on <i>k</i> immediately puts every lower special value ($`\zeta(k+1)`$ for even $`k < n`$, $`i L(\chi_{-4}, k+1)`$ for odd $`k < n`$) inside <i>F</i><sub><i>n</i></sub>.

2. **Dimension-to-Weight-Span Theorem for <i>L</i><sub><i>n</i></sub> (Section 2, Theorem 2.1).** For every <i>n</i> ≥ 1 and every $`Q \in \mathbb{Z}[x_1, \dots, x_n] \setminus \lbrace0\rbrace`$, $`T^{n-1} m(Q)`$ is a ℚ(<i>i</i>)-linear combination (and ℚ-linear for <i>n</i> = 1) of periods of a compatibly presented system <i>M</i><sub><i>Q</i></sub> defined **over ℚ**, whose 2-adic étale realization has **all geometric Frobenius weights in {0, 1, …, 2<i>n</i>}**. Consequently, $`T^n m(Q)`$ is realized by $`M_Q(-1)`$, whose geometric Frobenius weights all lie in **{2, 3, …, 2<i>n</i> + 2}** (weight span at most 2<i>n</i>).
   - For <i>n</i> = 1, $`2m(Q) = \log \beta`$ is realized directly over ℚ by $`H^1(\mathbb{G}_{m,\mathbb{Q}}, D_\beta)`$, where $`D_\beta`$ is the reduced union of {1} and the closed point of $`\mathbb{G}_{m,\mathbb{Q}}`$ cut out by the minimal polynomial of $`\beta`$.
   - For <i>n</i> ≥ 2, the proof inducts on <i>n</i> via Jensen's formula in <i>x</i><sub><i>n</i></sub>, a real Cayley-transformed doubled variety $`V_Q \subset \mathbb{A}^{n+1}_\mathbb{Q}`$ of pure dimension $`n-1`$, Hironaka strict normal crossings resolution of the reduced complement of the smooth open $`V_Q^\circ \times \mathbb{G}_m`$ together with the two graph boundaries, real-orthant pole elimination, sum-of-squares affine excision plus finite étale 2<sup><i>b</i></sup>-cover, and Kaliman–Zaidenberg affine suspension.

3. **Uniform Geometric Construction and Non-Splitting of the Target Extension <i>E</i><sub><i>m</i></sub> (Section 3, Proposition 3.2).** Set <i>m</i> := <i>n</i> + 1 ≥ 2, and take the ordinary point <i>z</i> = −1 (if <i>m</i> is odd) or <i>z</i> = <i>i</i> (if <i>m</i> is even) over <i>K</i> := ℚ(<i>i</i>). By Dupont–Fresán's affine polylogarithm pair $`(X_z, B_z)`$ with $`X_z = \mathbb{A}^m \setminus \lbrace1 - z t_1 \cdots t_m = 0\rbrace`$ (whose boundary faces $`\lbrace t_j = 0\rbrace, \lbrace t_j = 1\rbrace`$ are globally principal and SNC, hence compatibly presented by the exact same suspension as in §2.4) and the rational splitting $`[d]^*/d`$ of the Kummer motive $`\mathcal{K}_z`$ ($`d = \mathrm{ord}(z) \in \lbrace2, 4\rbrace`$), pulling back the top Tate summand yields a 2-dimensional compatibly presented extension $`0 \to \mathbb{Q}(0) \to E_m \to \mathbb{Q}(-m) \to 0`$ over <i>K</i> with period matrix $`\begin{pmatrix} 1 & \mathrm{Li}_m(z) \cr 0 & T^m \end{pmatrix}`$. In both parities $`\mathrm{Im}(\mathrm{Li}_m(z)/T^m) \ne 0`$, so <i>E</i><sub><i>m</i></sub> is non-split in $`\mathrm{MHS}_\mathbb{R}`$, hence defines a nonzero class in $`H^1_{\mathrm{mot}}(K, \mathbb{Z}(m)) \otimes \mathbb{Q}`$, whose 2-adic étale realization is non-split by the Beilinson–Lichtenbaum / finite-generation argument over <i>K</i> = ℚ(<i>i</i>).

4. **Frobenius Weight-Gap Separation via the Period Orbit Bound (Section 4, Proof of Theorem 1).** Adjoining the finitely many lower witnesses <i>P</i><sub><i>k</i></sub> ($`k < n`$) to any putative algebraic relation over <i>F</i><sub><i>n</i></sub>, we work directly on $`U = E_m \oplus M_{\mathrm{rest}}`$ with $`M_{\mathrm{rest}} = \mathbb{Q}(-1) \oplus \bigoplus_{\ell=1}^r M_{Q_\ell}(-1)`$ (no separate lower-weight target block needed). Using the semisimple part $`\gamma^{\mathrm{ss}}`$ of a power $`\gamma = F_{\mathfrak{p}}^s \in G_2(U)^\circ(\mathbb{Q}_2)`$ of one good geometric Frobenius ($`q = N(\mathfrak{p})^s`$), every eigenvalue of $`\mathrm{Ad}(\gamma^{\mathrm{ss}})`$ on $`\mathrm{End}(M_{\mathrm{rest},\text{ét}})`$ has modulus $`\ge q^{-n} > q^{-m}`$ (by Deligne's Weil I, with **no appeal to Tate's semisimplicity conjecture**), whereas the nilpotent generator $`X_0 \in \mathrm{Lie}(G_2(E_m)^\circ)`$ has eigenvalue $`q^{-m}`$. Descending to $`Y \in \mathrm{Lie}(G)(\mathbb{Q})`$ via Theorem 7.3 produces $`g(t) = I + tY \in G(\mathbb{C})`$ fixing every entry of $`c_{M_{\mathrm{rest}}}^{-1}`$ while shifting $`\mathrm{Li}_m(z) \mapsto \mathrm{Li}_m(z) + t T^m`$, contradicting Theorem 7.3.

---

## 1. Exact Closed-Form Evaluation of $`m(P_n)`$

Let $`\chi_{-4}`$ denote the primitive quadratic Dirichlet character modulo 4 ($`\chi_{-4}(2k+1) = (-1)^k`$, $`\chi_{-4}(2k) = 0`$), with $`L(\chi_{-4}, s) = \sum_{k=0}^\infty \frac{(-1)^k}{(2k+1)^s}`$ for $`\mathrm{Re}(s) > 0`$. Define the rational Taylor coefficients $`\alpha_{n, j} \in \mathbb{Q}`$ (<i>n</i> ≥ 1, $`j \ge 0`$) by
```math
\left(\frac{x}{\sin x}\right)^n = \sum_{j=0}^\infty \alpha_{n, j}\, x^{2j} \qquad (|x| < \pi). \qquad (1.1)
```
Since $`\frac{x}{\sin x} = 1 + \sum_{k=1}^\infty \frac{2(2^{2k-1}-1)|B_{2k}|}{(2k)!} x^{2k}`$ has strictly positive rational Taylor coefficients, we have $`\alpha_{n, 0} = 1`$ and $`\alpha_{n, j} \in \mathbb{Q}_{>0}`$ for all <i>n</i> ≥ 1 and $`j \ge 0`$. Recall $`T := 2\pi i`$.

> **Theorem 1.1 (Exact Evaluation of $`m(P_n)`$; cf. Lalín 2006).**
> For every integer <i>n</i> ≥ 1, the polynomial $`P_n(x_1, \dots, x_n, y) = y \prod_{j=1}^n (1 + x_j) + \prod_{j=1}^n (1 - x_j) \in \mathbb{Z}[x_1, \dots, x_n, y] \setminus \lbrace0\rbrace`$ has logarithmic Mahler measure:
> - **If <i>n</i> is even:**
>
>   $`\displaystyle m(P_n) = \sum_{j=0}^{\frac{n}{2}-1} \frac{\alpha_{n, j}(n - 2j)(2^{n+1-2j} - 1)}{2} \cdot \frac{\zeta(n + 1 - 2j)}{\pi^{n - 2j}}, \qquad (1.2)`$
>
>   and therefore
>
>   $`\displaystyle T^n m(P_n) = \sum_{j=0}^{\frac{n}{2}-1} \tilde{c}_{n, j} \, T^{2j} \, \zeta(n + 1 - 2j), \qquad \tilde{c}_{n, j} := (-1)^{\frac{n}{2}+j} 2^{n-2j-1} \alpha_{n, j} (n - 2j) (2^{n+1-2j} - 1) \in \mathbb{Q}^\times, \qquad (1.3)`$
>
>   with leading ($`j = 0`$) coefficient $`\tilde{c}_{n, 0} = (-1)^{n/2} 2^{n-1} n (2^{n+1} - 1) \ne 0`$.
> - **If <i>n</i> is odd:**
>
>   $`\displaystyle m(P_n) = \sum_{j=0}^{\frac{n-1}{2}} \alpha_{n, j}(n - 2j) 2^{n - 2j} \cdot \frac{L(\chi_{-4}, n + 1 - 2j)}{\pi^{n - 2j}}, \qquad (1.4)`$
>
>   and therefore
>
>   $`\displaystyle T^n m(P_n) = \sum_{j=0}^{\frac{n-1}{2}} \tilde{d}_{n, j} \, T^{2j} \, \big(i L(\chi_{-4}, n + 1 - 2j)\big), \qquad \tilde{d}_{n, j} := (-1)^{\frac{n-1}{2}+j} 4^{n-2j} \alpha_{n, j} (n - 2j) \in \mathbb{Q}^\times, \qquad (1.5)`$
>
>   with leading ($`j = 0`$) coefficient $`\tilde{d}_{n, 0} = (-1)^{(n-1)/2} n \cdot 4^n \ne 0`$.

*Proof.*

**Step 1 (Integrability and Jensen's formula in <i>y</i>).** Write $`A(x) = \prod_{j=1}^n (1 + x_j)`$ and $`B(x) = \prod_{j=1}^n (1 - x_j)`$ for $`x = (x_1, \dots, x_n) \in \mathbb{T}^n`$. For any $`w \in \mathbb{C}`$, Jensen's formula gives $`\int_0^1 \log|e^{2\pi i \phi} + w|\,d\phi = \log^+|w| \ge 0`$, while $`|e^{2\pi i \phi} + w| \le 1 + |w|`$, so
```math
\int_0^1 \big|\log|e^{2\pi i \phi} + w|\big|\, d\phi = 2\int_0^1 \log^+|e^{2\pi i \phi} + w|\, d\phi - \int_0^1 \log|e^{2\pi i \phi} + w|\, d\phi \le 2\log(1 + |w|). \qquad (1.6)
```
Hence for $`A(x) \ne 0`$ (which holds outside a null set on $`\mathbb{T}^n`$),
```math
\int_0^1 \big|\log|A(x) e^{2\pi i \phi} + B(x)|\big|\, d\phi \le |\log|A(x)|| + 2\log\!\left(1 + \frac{|B(x)|}{|A(x)|}\right) \le 3|\log|A(x)|| + 2\log(|A(x)| + |B(x)|).
```
Because $`|A(x)| + |B(x)| \le 2^{n+1}`$ and $`\log|1 + e^{i\theta}| = \log(2|\cos(\theta/2)|) \in L^1(-\pi, \pi)`$, we have $`\log|P_n| \in L^1(\mathbb{T}^{n+1})`$. By Fubini's theorem and Jensen's formula in <i>y</i>,
```math
m(P_n) = \int_{\mathbb{T}^n} \left(\log|A(x)| + \log^+\!\left|\frac{B(x)}{A(x)}\right|\right) d\mu(x).
```
Since $`\int_{-\pi}^\pi \log|1 + e^{i\theta}| \frac{d\theta}{2\pi} = m(1 + x) = 0`$, we obtain $`\int_{\mathbb{T}^n} \log|A(x)|\,d\mu = 0`$, and thus
```math
m(P_n) = \frac{1}{(2\pi)^n} \int_{(-\pi, \pi)^n} \log^+\!\left|\prod_{j=1}^n \frac{1 - e^{i\theta_j}}{1 + e^{i\theta_j}}\right| d\theta_1 \cdots d\theta_n.
```

**Step 2 (Hyperbolic-secant law and characteristic function).** For $`\theta \in (-\pi, \pi) \setminus \lbrace0\rbrace`$,
```math
\frac{1 - e^{i\theta}}{1 + e^{i\theta}} = -i \tan(\theta/2), \qquad \left|\frac{1 - e^{i\theta}}{1 + e^{i\theta}}\right| = |\tan(\theta/2)|.
```
Let $`\theta_1, \dots, \theta_n`$ be independent $`\mathrm{Unif}(-\pi, \pi)`$ random variables, and set $`X_j := \log|\tan(\theta_j/2)|`$, $`S_n := X_1 + \dots + X_n`$. By $`\theta \mapsto -\theta`$ symmetry, $`\mathbb{P}(X_1 \le x) = \frac{2}{\pi}\arctan(e^x)`$ for all <i>x</i> ∈ ℝ, so <i>X</i><sub>1</sub> has the symmetric probability density $`f_{X_1}(x) = \frac{1}{\pi \cosh x}`$ (<i>x</i> ∈ ℝ). In particular $`X_1 \in L^1`$, $`S_n \stackrel{d}{=} -S_n`$, and $`m(P_n) = \mathbb{E}[\max(S_n, 0)] = \frac{1}{2}\mathbb{E}[|S_n|]`$. Integrating $`\frac{e^{itx}}{\pi \cosh x}`$ around the rectangle $`[-R, R] \times [0, i\pi]`$ (enclosing the single simple pole $`x = i\pi/2`$ with residue $`\frac{e^{-\pi t/2}}{\pi i}`$, using $`\cosh(x + i\pi) = -\cosh x`$) gives $`(1 + e^{-\pi t})\mathbb{E}[e^{itX_1}] = 2e^{-\pi t/2}`$, hence
```math
\mathbb{E}[e^{itX_1}] = \frac{1}{\cosh(\pi t / 2)}, \qquad \mathbb{E}[\cos(t S_n)] = \mathbb{E}[e^{it S_n}] = \mathrm{sech}^n(\pi t / 2) \qquad (t \in \mathbb{R}).
```

**Step 3 (Tonelli identity).** For every real number $`s \in \mathbb{R}`$, $`\int_0^\infty \frac{1 - \cos(ts)}{t^2}\,dt = \frac{\pi}{2}|s|`$. Since $`\frac{1 - \cos(t S_n)}{t^2} \ge 0`$, Tonelli's theorem gives
```math
m(P_n) = \frac{1}{2}\mathbb{E}[|S_n|] = \frac{1}{\pi}\int_0^\infty \frac{1 - \mathrm{sech}^n(\pi t / 2)}{t^2}\,dt = \frac{1}{2}\int_0^\infty \frac{1 - \mathrm{sech}^n u}{u^2}\,du = \frac{1}{4}\int_{-\infty}^\infty g_n(u)\,du, \qquad (1.7)
```
where $`u = \pi t / 2`$ and $`g_n(u) := (1 - \mathrm{sech}^n u)/u^2`$.

**Step 4 (Contour integration and residues).** The function $`g_n(u)`$ is even, holomorphic at $`u = 0`$ (since $`1 - \mathrm{sech}^n u = \frac{n}{2}u^2 + O(u^4)`$), and meromorphic on ℂ with poles of order <i>n</i> precisely at $`u_k = i\pi(k + \frac{1}{2})`$, $`k \in \mathbb{Z}`$. On the positively oriented rectangle with vertices $`-R, R, R + i\pi M, -R + i\pi M`$ ($`M \in \mathbb{Z}_{>0}`$, $`R > 0`$):
- On the vertical edges $`u = \pm R + iy`$ ($`0 \le y \le \pi M`$), $`|\cosh u| \ge \sinh R`$, so $`|g_n(u)| \le \frac{1 + \mathrm{csch}^n R}{R^2}`$; the vertical integrals vanish as $`O(M/R^2) \to 0`$ when $`R \to \infty`$.
- On the top edge $`u = x + i\pi M`$ (<i>x</i> ∈ ℝ), $`\cosh(x + i\pi M) = (-1)^M \cosh x`$, so $`|\mathrm{sech}^n u| = \mathrm{sech}^n x \le 1`$, giving $`\left|\int_{-\infty}^\infty g_n(x + i\pi M)\,dx\right| \le \int_{-\infty}^\infty \frac{2\,dx}{x^2 + \pi^2 M^2} = \frac{2}{M} \to 0`$ as $`M \to \infty`$.

By the residue theorem, $`m(P_n) = \frac{\pi i}{2}\sum_{k=0}^\infty \mathrm{Res}_{u = u_k}\!\left(-\frac{\mathrm{sech}^n u}{u^2}\right)`$. Near $`u = u_k + \varepsilon`$, $`\cosh(u_k + \varepsilon) = i(-1)^k \sinh \varepsilon`$, so by (1.1) with $`x = i\varepsilon`$,
```math
\mathrm{sech}^n(u_k + \varepsilon) = (-i)^n (-1)^{kn} \varepsilon^{-n} \sum_{j=0}^\infty (-1)^j \alpha_{n, j}\,\varepsilon^{2j}.
```
Multiplying by $`\frac{1}{(u_k + \varepsilon)^2} = \sum_{r=0}^\infty (-1)^r (r+1) \frac{\varepsilon^r}{u_k^{r+2}}`$ and taking the $`\varepsilon^{-1}`$ coefficient ($`r = n - 1 - 2j`$, $`0 \le j \le \lfloor (n-1)/2 \rfloor`$), the prefactors simplify as
```math
\frac{\pi i}{2}\cdot\big[-(-i)^n (-1)^{n-1-2j} (-1)^j\big]\cdot i^{-(n+1)} (-1)^j = \frac{\pi}{2},
```
yielding
```math
m(P_n) = \frac{1}{2}\sum_{j=0}^{\lfloor (n-1)/2 \rfloor} \alpha_{n, j}\,\frac{n - 2j}{\pi^{n - 2j}} \sum_{k=0}^\infty \frac{(-1)^{kn}}{(k + 1/2)^{n + 1 - 2j}}.
```
Evaluating the inner sum at $`p := n + 1 - 2j \ge 2`$ gives $`(2^p - 1)\zeta(p)`$ when <i>n</i> is even and $`2^p L(\chi_{-4}, p)`$ when <i>n</i> is odd, establishing (1.2) and (1.4). Multiplying by $`T^n = (2\pi i)^n`$ via $`T^n / \pi^{n-2j} = (-1)^{\frac{n}{2}+j} 2^{n-2j} T^{2j}`$ (<i>n</i> even) and $`T^n / \pi^{n-2j} = (-1)^{\frac{n-1}{2}+j} 2^{n-2j} T^{2j}\cdot i`$ (<i>n</i> odd) gives (1.3) and (1.5). ∎

### Concrete examples

| $`n`$ | Variables | Witness $`P_n`$ | Exact $`m(P_n)`$ | Exact $`T^n m(P_n)`$ ($`T = 2\pi i`$) |
| :---: | :---: | :--- | :--- | :--- |
| $`1`$ | $`2`$ | $`(1+x_1)y + (1-x_1)`$ | $`\frac{2}{\pi} L(\chi_{-4}, 2) = \frac{2G}{\pi}`$ | $`4\, i L(\chi_{-4}, 2)`$ |
| $`2`$ | $`3`$ | $`(1+x_1)(1+x_2)y + (1-x_1)(1-x_2)`$ | $`\frac{7}{\pi^2}\zeta(3)`$ | $`-28\,\zeta(3)`$ |
| $`3`$ | $`4`$ | $`y\prod_{j=1}^3(1+x_j)+\prod_{j=1}^3(1-x_j)`$ | $`\frac{24}{\pi^3} L(\chi_{-4}, 4) + \frac{1}{\pi} L(\chi_{-4}, 2)`$ | $`-192\,i L(\chi_{-4}, 4) + 2 T^2\,i L(\chi_{-4}, 2)`$ |
| $`4`$ | $`5`$ | $`y\prod_{j=1}^4(1+x_j)+\prod_{j=1}^4(1-x_j)`$ | $`\frac{62}{\pi^4}\zeta(5) + \frac{14}{3\pi^2}\zeta(3)`$ | $`992\,\zeta(5) - \frac{56}{3} T^2\,\zeta(3)`$ |
| $`5`$ | $`6`$ | $`y\prod_{j=1}^5(1+x_j)+\prod_{j=1}^5(1-x_j)`$ | $`\frac{160}{\pi^5} L(\chi_{-4}, 6) + \frac{20}{\pi^3} L(\chi_{-4}, 4) + \frac{3}{4\pi} L(\chi_{-4}, 2)`$ | $`5120\,i L(\chi_{-4}, 6) - 160 T^2\,i L(\chi_{-4}, 4) + \frac{3}{2} T^4\,i L(\chi_{-4}, 2)`$ |
| $`6`$ | $`7`$ | $`y\prod_{j=1}^6(1+x_j)+\prod_{j=1}^6(1-x_j)`$ | $`\frac{381}{\pi^6}\zeta(7) + \frac{62}{\pi^4}\zeta(5) + \frac{56}{15\pi^2}\zeta(3)`$ | $`-24384\,\zeta(7) + 992 T^2\,\zeta(5) - \frac{224}{15} T^4\,\zeta(3)`$ |

**Corollary 1.2 (Lower special values belong to <i>F</i><sub><i>n</i></sub>).** *For every integer <i>n</i> ≥ 1 and every 1 ≤ <i>k</i> < <i>n</i>, we have $`\zeta(k + 1) \in F_n`$ when <i>k</i> is even and $`i L(\chi_{-4}, k + 1) \in F_n`$ when <i>k</i> is odd.*

*Proof.* For 1 ≤ <i>k</i> < <i>n</i>, <i>P</i><sub><i>k</i></sub> has $`k + 1 \le n`$ variables, so $`m(P_k) \in L_n \subset F_n`$ and $`T = 2\pi i \in F_n`$. Inducting on <i>k</i> in (1.3) and (1.5) (using the nonzero leading coefficient for the relevant parity and the fact that the remaining indices $`k - 2j`$ are strictly smaller) yields the claim immediately. ∎

---

## 2. The Dimension-to-Weight-Span Theorem for <i>L</i><sub><i>n</i></sub>

We work with **compatibly presented systems over a number field <i>K</i>** in the sense of OpenAI's *Monodromy and algebraic relations among periods* (§1, §5.3, §8.1, Theorem 7.3): finite-dimensional systems equipped with rational Betti realizations <i>M</i><sub><i>B</i></sub> (with integral Betti lattice modulo torsion and mixed Hodge structure), algebraic de Rham realizations $`M_{\mathrm{dR}}`$ over <i>K</i>, and 2-adic étale realizations $`M_{\text{ét}} \cong M_B \otimes_\mathbb{Q} \mathbb{Q}_2`$ (with continuous <i>G</i><sub><i>K</i></sub>-action), generated from Tate lines $`\mathbb{Q}(k)`$ and the cohomology of smooth quasi-projective varieties over <i>K</i> (or pairs relative to smooth divisors) by finite direct sums, tensor products, and compatible subquotients (using saturated intersections and quotient lattices on the free integral Betti lattices, as in §8.1 of *Monodromy and algebraic relations among periods*).

We use **cohomological weight conventions** throughout:
- $`H^1(\mathbb{G}_m) = \mathbb{Q}(-1)`$ has weight $`+2`$, period $`T = 2\pi i`$, and **geometric Frobenius** $`F_{\mathfrak{p}}`$ at a good prime $`\mathfrak{p}`$ acts on $`\mathbb{Q}_2(-1)`$ by $`N(\mathfrak{p})^{+1}`$.
- For a smooth projective variety <i>X</i> over <i>K</i>, Deligne's Weil I theorem (1974) implies that at any prime $`\mathfrak{p} \nmid 2`$ of good reduction, every eigenvalue $`\alpha \in \overline{\mathbb{Q}}_2`$ of geometric Frobenius $`F_{\mathfrak{p}}`$ on $`H^k_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_2)`$ satisfies $`|\iota(\alpha)| = N(\mathfrak{p})^{k/2}`$ for every embedding $`\iota: \overline{\mathbb{Q}}_2 \hookrightarrow \mathbb{C}`$.
- We say a compatibly presented system <i>M</i> over <i>K</i> has **Frobenius weights in $`[a, b]`$** if outside a finite set <i>S</i> of bad primes (including all $`\mathfrak{p} \mid 2`$), every eigenvalue $`\alpha`$ of geometric Frobenius $`F_{\mathfrak{p}}`$ on $`M_{\text{ét}}`$ satisfies $`|\iota(\alpha)| = N(\mathfrak{p})^{w/2}`$ for some integer $`w \in [a, b]`$. Note that base-changing <i>M</i> to any finite extension $`K'/K`$ preserves the weight interval $`[a, b]`$, since if $`\mathfrak{P} \mid \mathfrak{p}`$ has residue degree <i>f</i>, then $`F_{\mathfrak{P}} = F_{\mathfrak{p}}^f`$ and $`N(\mathfrak{P}) = N(\mathfrak{p})^f`$.

> **Theorem 2.1 (Dimension-to-Weight-Span Theorem for <i>L</i><sub><i>n</i></sub>).**
> For every integer <i>n</i> ≥ 1 and every nonzero polynomial $`Q \in \mathbb{Z}[x_1, \dots, x_n] \setminus \lbrace0\rbrace`$, there exists a compatibly presented system <i>M</i><sub><i>Q</i></sub> **defined over ℚ** such that:
> 1. $`T^{n-1} m(Q)`$ is a ℚ(<i>i</i>)-linear combination (and a ℚ-linear combination when <i>n</i> = 1) of entries of the period matrix $`c_{M_Q}^{-1}`$;
> 2. all geometric Frobenius weights of <i>M</i><sub><i>Q</i></sub> lie in {0, 1, …, 2<i>n</i>}.
>
> Consequently, $`T^n m(Q)`$ is a ℚ(<i>i</i>)-linear combination of entries of the period matrix of $`M_Q(-1) := M_Q \otimes \mathbb{Q}(-1)`$ (defined over ℚ), whose geometric Frobenius weights all lie in {2, 3, …, 2<i>n</i> + 2}.

We prove Theorem 2.1 by induction on <i>n</i> ≥ 1.

### 2.1 Integrability of $`\log|Q|`$ and Rational Base Case <i>n</i> = 1

**Lemma 2.2 (Integrability and Jensen decomposition).** *For every <i>n</i> ≥ 1 and every nonzero $`Q \in \mathbb{C}[x_1, \dots, x_n]`$, $`\log|Q| \in L^1(\mathbb{T}^n)`$. If <i>n</i> ≥ 2 and $`Q(x', x_n) = a_d(x') x_n^d + \dots + a_0(x')`$ with $`d = \deg_{x_n}(Q) \ge 1`$ and $`a_d \ne 0`$, then*
```math
m(Q) = m(a_d) + \frac{1}{T^{n-1}} \int_{\mathbb{T}^{n-1}} \left(\sum_{j : |u_j(x')| > 1} \log|u_j(x')|\right) \frac{dx_1}{x_1} \wedge \cdots \wedge \frac{dx_{n-1}}{x_{n-1}}, \qquad (2.1)
```
*where $`u_1(x'), \dots, u_d(x')`$ are the roots of $`Q(x', \cdot) = 0`$ (counted with multiplicity) for $`x' \in \mathbb{T}^{n-1}`$ outside $`\lbrace a_d(x') = 0\rbrace`$, and both terms on the right-hand side are finite.*

*Proof.* We induct on <i>n</i>. For <i>n</i> = 1, factoring $`Q(x_1) = a_d \prod_{j=1}^d (x_1 - \alpha_j)`$ and applying (1.6) to each linear factor gives $`\log|Q| \in L^1(\mathbb{T}^1)`$ and $`m(Q) = \log|a_d| + \sum_{|\alpha_j| > 1} \log|\alpha_j|`$. For <i>n</i> ≥ 2, outside the null set $`\lbrace a_d(x') = 0\rbrace \subset \mathbb{T}^{n-1}`$, factoring $`Q(x', x_n) = a_d(x') \prod_{j=1}^d (x_n - u_j(x'))`$ and applying (1.6) gives
```math
\int_0^1 \big|\log|Q(x', e^{2\pi i \phi})|\big|\, d\phi \le |\log|a_d(x')|| + 2\sum_{j=1}^d \log(1 + |u_j(x')|).
```
Since $`|Q(x', e^{2\pi i \phi})| \le \|Q\|_{\ell^1}`$ on $`\mathbb{T}^n`$, Jensen's formula in <i>x</i><sub><i>n</i></sub> yields $`\sum_{j=1}^d \log^+|u_j(x')| = m(Q(x', \cdot)) - \log|a_d(x')| \le \log\|Q\|_{\ell^1} - \log|a_d(x')|`$, so $`\sum_{j=1}^d \log(1 + |u_j(x')|) \le d\log 2 + \log\|Q\|_{\ell^1} - \log|a_d(x')|`$. By the induction hypothesis, $`\log|a_d| \in L^1(\mathbb{T}^{n-1})`$, proving $`\log|Q| \in L^1(\mathbb{T}^n)`$ by Tonelli's theorem. Fubini's theorem and 1-variable Jensen's formula in <i>x</i><sub><i>n</i></sub> then give (2.1), since $`\frac{dx_j}{x_j} = i\,d\theta_j`$ on $`x_j = e^{i\theta_j}`$. ∎

**Base case <i>n</i> = 1 of Theorem 2.1 (defined over ℚ).** For $`Q \in \mathbb{Z}[x_1] \setminus \lbrace0\rbrace`$ with leading coefficient <i>a</i><sub><i>d</i></sub> and roots $`\alpha_1, \dots, \alpha_d \in \overline{\mathbb{Q}}`$,
```math
2 m(Q) = \log\!\left(a_d^2 \prod_{|\alpha_j| > 1} \alpha_j \overline{\alpha_j}\right) = \log \beta
```
for a real algebraic number $`\beta \in \overline{\mathbb{Q}}^\times \cap \mathbb{R}_{>0}`$. If $`\beta = 1`$, then $`m(Q) = 0`$ and we take $`M_Q = \mathbb{Q}(0)`$ (weight 0). If $`\beta \ne 1`$, let $`D_\beta \subset \mathbb{G}_{m,\mathbb{Q}}`$ be the reduced union of {1} and the closed point of $`\mathbb{G}_{m,\mathbb{Q}}`$ cut out by the minimal polynomial of $`\beta`$ over ℚ. Because $`\beta \in \overline{\mathbb{Q}}^\times \setminus \lbrace1\rbrace`$ is separable over ℚ, $`D_\beta`$ is a **smooth 0-dimensional divisor defined over ℚ** on the smooth affine curve $`\mathbb{G}_{m,\mathbb{Q}}`$. Set $`M_Q := H^1(\mathbb{G}_{m,\mathbb{Q}}, D_\beta)`$. Then:
1. The real interval $`[1, \beta] \subset \mathbb{G}_m(\mathbb{C})`$ defines a rational relative Betti 1-chain in $`H_1(\mathbb{G}_m(\mathbb{C}), D_\beta(\mathbb{C}); \mathbb{Q})`$ and $`dt/t`$ defines a ℚ-rational algebraic de Rham class in $`H^1_{\mathrm{dR}}(\mathbb{G}_{m,\mathbb{Q}}, D_\beta)`$, whose period pairing is $`\int_1^\beta \frac{dt}{t} = \log \beta = 2m(Q)`$; hence $`m(Q)`$ is a ℚ-multiple of an entry of $`c_{M_Q}^{-1}`$.
2. The Galois-equivariant long exact sequence of the pair $`(\mathbb{G}_{m,\mathbb{Q}}, D_\beta)`$ reads

   $`\displaystyle 0 \longrightarrow \widetilde{H}^0_{\text{ét}}(D_{\beta,\overline{\mathbb{Q}}}, \mathbb{Q}_2) \longrightarrow H^1_{\text{ét}}(\mathbb{G}_{m,\overline{\mathbb{Q}}}, D_{\beta,\overline{\mathbb{Q}}}; \mathbb{Q}_2) \longrightarrow H^1_{\text{ét}}(\mathbb{G}_{m,\overline{\mathbb{Q}}}, \mathbb{Q}_2) \longrightarrow 0.`$

   Since $`H^0_{\text{ét}}(D_{\beta,\overline{\mathbb{Q}}}, \mathbb{Q}_2)`$ is a finite permutation representation of $`G_\mathbb{Q}`$ (all Frobenius eigenvalues are roots of unity, hence pure of weight 0) and $`H^1_{\text{ét}}(\mathbb{G}_{m,\overline{\mathbb{Q}}}, \mathbb{Q}_2) = \mathbb{Q}_2(-1)`$ is pure of weight 2, all geometric Frobenius weights of <i>M</i><sub><i>Q</i></sub> lie in $`\lbrace0, 2\rbrace \subset [0, 2]`$.

This proves Theorem 2.1 for <i>n</i> = 1 with <i>M</i><sub><i>Q</i></sub> defined over ℚ.

### 2.2 Real Cayley Doubled Variety and Convergent Semialgebraic Integral (<i>n</i> ≥ 2)

Now let <i>n</i> ≥ 2 and assume Theorem 2.1 holds for <i>n</i> − 1. The units ±1 have measure zero and may be treated by the trivial system. Because $`m(Q_1 Q_2) = m(Q_1) + m(Q_2)`$ and direct sums preserve compatible presentations over ℚ and the weight range $`[0, 2n]`$, we may factor <i>Q</i> in $`\mathbb{Z}[x_1, \dots, x_n]`$ and assume **<i>Q</i> is irreducible in $`\mathbb{Z}[x_1, \dots, x_n]`$**.

- If $`\deg_{x_n}(Q) = 0`$, then $`Q \in \mathbb{Z}[x_1, \dots, x_{n-1}] \setminus \lbrace0\rbrace`$. By the induction hypothesis, $`T^{n-2} m(Q)`$ is realized by $`M'_Q`$ over ℚ with weights in $`[0, 2n-2]`$; setting $`M_Q := M'_Q(-1)`$ realizes $`T^{n-1} m(Q)`$ over ℚ with weights in $`[2, 2n] \subset [0, 2n]`$.
- If $`Q = \pm x_n`$, then $`m(Q) = 0`$ (take $`M_Q = \mathbb{Q}(0)`$).

Assume therefore that <i>Q</i> is irreducible, $`d := \deg_{x_n}(Q) \ge 1`$, and $`Q \ne \pm x_n`$; write $`Q(x', x_n) = \sum_{k=0}^d a_k(x') x_n^k`$ with $`a_d, a_0 \in \mathbb{Z}[x_1, \dots, x_{n-1}] \setminus \lbrace0\rbrace`$. By the induction hypothesis, $`T^{n-1} m(a_d)`$ is realized over ℚ by $`M'_{a_d}(-1)`$ with weights in $`[2, 2n] \subset [0, 2n]`$. By Lemma 2.2, it remains to realize the convergent integral
```math
J(Q) := 2 T^{n-1}\big(m(Q) - m(a_d)\big) = \int_{\mathbb{T}^{n-1}} \left(\sum_{|u_j(x')| > 1} \log\big(u_j(x')\overline{u_j(x')}\big)\right) \frac{dx_1}{x_1}\wedge\cdots\wedge\frac{dx_{n-1}}{x_{n-1}}. \qquad (2.2)
```

**Cayley realification over ℚ.** Introduce affine coordinates $`s' = (s_1, \dots, s_{n-1}) \in \mathbb{A}^{n-1}_\mathbb{Q}`$ and $`(\alpha, \beta) \in \mathbb{A}^2_\mathbb{Q}`$ via
```math
x_j = \frac{1 + i s_j}{1 - i s_j} \qquad (j = 1, \dots, n-1), \qquad u = \alpha + i\beta, \qquad v = \alpha - i\beta.
```
For real $`s_j \in \mathbb{R}`$, $`x_j = e^{i\theta_j}`$ sweeps $`\mathbb{T}^1 \setminus \lbrace-1\rbrace`$ bijectively with $`s_j = \tan(\theta_j/2)`$ strictly increasing, and $`\frac{dx_j}{x_j} = \frac{2i\,ds_j}{1 + s_j^2}`$, $`uv = \alpha^2 + \beta^2`$. Setting $`d_j := \deg_{x_j}(Q)`$ and clearing denominators in $`\widetilde{Q}(s', \alpha, \beta) := \prod_{j=1}^{n-1}(1 - i s_j)^{d_j} Q\!\left(\frac{1+is'}{1-is'}, \alpha + i\beta\right) = F_1 + i F_2`$ produces $`F_1, F_2 \in \mathbb{Z}[s_1, \dots, s_{n-1}, \alpha, \beta]`$. Over ℚ(<i>i</i>), $`(u, v) = (\alpha + i\beta, \alpha - i\beta)`$ identifies $`\lbrace F_1 = F_2 = 0\rbrace`$ (away from $`\prod(1+s_j^2) = 0`$) with $`\lbrace Q(x', u) = 0,\; Q(x'^{-1}, v) = 0\rbrace`$.

Let $`\Delta_{x_n}(x') \in \mathbb{Z}[x_1, \dots, x_{n-1}] \setminus \lbrace0\rbrace`$ be the discriminant of $`Q(x', x_n)`$ with respect to <i>x</i><sub><i>n</i></sub> (nonzero because <i>Q</i> is irreducible in characteristic 0). Choose $`N_j \ge 1`$ large enough that
```math
D_Q(s') := \prod_{j=1}^{n-1}(1 + s_j^2)^{N_j} \cdot \big(a_d(x')a_0(x')\Delta_{x_n}(x')\big)\big(a_d(x'^{-1})a_0(x'^{-1})\Delta_{x_n}(x'^{-1})\big)
```
is a polynomial in $`s'`$; invariance under $`i \mapsto -i`$ implies $`D_Q \in \mathbb{Q}[s_1, \dots, s_{n-1}] \setminus \lbrace0\rbrace`$. Define
```math
U_0 := \mathbb{A}^{n-1}_\mathbb{Q} \setminus \left\lbrace D_Q(s') \prod_{j=1}^{n-1}(1 + s_j^2) = 0 \right\rbrace, \qquad V_Q^\circ := \lbrace(s', \alpha, \beta) \in U_0 \times \mathbb{A}^2_\mathbb{Q} : F_1(s', \alpha, \beta) = F_2(s', \alpha, \beta) = 0\rbrace.
```

**Lemma 2.3 (Structure of <i>V</i><sub><i>Q</i></sub> and its real locus).**
1. *The projection $`\pi_0: V_Q^\circ \to U_0`$ is finite étale of degree $`d^2`$. Consequently, $`V_Q^\circ`$ is smooth of pure dimension <i>n</i> − 1, and its Zariski closure $`V_Q := \overline{V_Q^\circ} \subset \mathbb{A}^{n+1}_\mathbb{Q}`$ is an affine ℚ-variety of pure dimension <i>n</i> − 1.*
2. *Over every real point $`s' \in U_0(\mathbb{R})`$, the real fiber $`\pi_0^{-1}(s')(\mathbb{R})`$ consists of **precisely** the <i>d</i> points $`(s', \mathrm{Re}\,u_j(x'), \mathrm{Im}\,u_j(x'))`$ corresponding to the <i>d</i> distinct nonzero complex roots $`u_1(x'), \dots, u_d(x')`$ of $`Q(x', \cdot) = 0`$.*

*Proof.* (1) After extending scalars to ℚ(<i>i</i>), on <i>U</i><sub>0</sub> the two leading coefficients and discriminants are invertible. Dividing by the respective leading coefficients makes both equations monic. The corresponding algebras are finite free of rank <i>d</i> and étale by the discriminant criterion. Their tensor product is finite étale of rank $`d^2`$, and this property descends to ℚ. In each geometric fiber, $`Q(x', u) = 0`$ and $`Q(x'^{-1}, v) = 0`$ each have <i>d</i> simple nonzero roots; hence $`\pi_0`$ is finite étale of degree $`d^2`$. Every irreducible component of the closure <i>V</i><sub><i>Q</i></sub> is the closure of a component of the finite étale locus, so has dimension <i>n</i> − 1; there are no additional irreducible components supported over the excluded locus (though individual fibers there may have larger dimension). (2) For $`s' \in U_0(\mathbb{R})`$, $`x'^{-1} = \overline{x'}`$, so the roots of $`Q(x'^{-1}, \cdot) = 0`$ are $`\overline{u_1}, \dots, \overline{u_d}`$. A geometric fiber point $`(u_j, \overline{u_k})`$ has both $`\alpha = (u_j + \overline{u_k})/2`$ and $`\beta = (u_j - \overline{u_k})/(2i)`$ real if and only if $`\overline{u_k} = \overline{u_j}`$, i.e., $`k = j`$. ∎

Define the <i>n</i>-dimensional ℚ-variety $`X_Q := V_Q \times \mathbb{A}^1_\mathbb{Q}`$ (with coordinate <i>t</i>), its smooth open subvariety $`X_Q^\circ := V_Q^\circ \times \mathbb{G}_{m,\mathbb{Q}} \subset X_Q`$, the nowhere-vanishing regular algebraic <i>n</i>-form on $`X_Q^\circ`$
```math
\omega_0 := \frac{ds_1}{1 + s_1^2} \wedge \cdots \wedge \frac{ds_{n-1}}{1 + s_{n-1}^2} \wedge \frac{dt}{t} \in \Omega^n(X_Q^\circ), \qquad \omega := (2i)^{n-1} \omega_0, \qquad (2.3)
```
and the open real semialgebraic domain
```math
\Gamma^\circ := \lbrace(s', \alpha, \beta, t) \in V_Q^\circ(\mathbb{R}) \times \mathbb{R} : 1 < t < \alpha^2 + \beta^2\rbrace \subset X_Q^\circ(\mathbb{R}). \qquad (2.4)
```
Because $`\pi_0 \times \mathrm{id}: V_Q^\circ(\mathbb{R}) \times \mathbb{R}_{>0} \to U_0(\mathbb{R}) \times \mathbb{R}_{>0}`$ is a real local diffeomorphism, pulling back the standard orientation $`ds_1 \wedge \cdots \wedge ds_{n-1} \wedge dt`$ makes all <i>d</i> real sheet contributions add with sign $`+1`$. By Lemma 2.3(2) and (2.2),
```math
J(Q) = \int_{\Gamma^\circ} \omega = (2i)^{n-1} \int_{\Gamma^\circ} \omega_0, \qquad \text{with } \int_{\Gamma^\circ} |\omega_0| < \infty. \qquad (2.5)
```

### 2.3 Hironaka SNC Resolution and Pole Elimination

Let $`\overline{X}_Q`$ be a projective closure of <i>X</i><sub><i>Q</i></sub> over ℚ (of pure dimension <i>n</i>, not assumed normal), and define the reduced proper closed ℚ-subvariety
```math
Z := \big(\overline{X}_Q \setminus X_Q^\circ\big)_{\mathrm{red}} \;\cup\; \overline{\lbrace t = 1\rbrace} \;\cup\; \overline{\lbrace t = \alpha^2 + \beta^2\rbrace} \subset \overline{X}_Q,
```
where the two closures are taken in $`\overline{X}_Q`$. Note that $`\overline{X}_Q \setminus Z \subset X_Q^\circ`$ is smooth over ℚ and $`\omega_0`$ is regular and **nowhere vanishing** on $`\overline{X}_Q \setminus Z`$.

By Hironaka's embedded resolution of singularities in characteristic zero over ℚ (Hironaka 1964; Kollár, *Lectures on Resolution of Singularities*, 2007, Theorem 3.35), there exists a projective birational morphism $`\pi: \widetilde{X} \to \overline{X}_Q`$ over ℚ such that:
- $`\widetilde{X}`$ is **smooth projective** of pure dimension <i>n</i> over ℚ;
- π is an isomorphism over the smooth open $`\overline{X}_Q \setminus Z`$;
- $`\widetilde{Z} := \pi^{-1}(Z)_{\mathrm{red}} = \bigcup_{a=1}^M E_a`$ is a **strict normal crossings (SNC) divisor over ℚ**, meaning that **every ℚ-irreducible component <i>E</i><sub><i>a</i></sub> is smooth over ℚ** (hence its geometric components over $`\overline{\mathbb{Q}}`$ are pairwise disjoint) and all intersections of distinct components are transverse.

Because $`\widetilde{X}`$ is smooth and $`\pi^*\omega_0`$ is regular and nowhere vanishing on $`\widetilde{X} \setminus \widetilde{Z} \cong \overline{X}_Q \setminus Z`$, the divisor $`\mathrm{div}_{\widetilde{X}}(\pi^*\omega_0)`$ (both zeros and poles) is well-defined on $`\widetilde{X}`$ and is **supported entirely on $`\widetilde{Z}`$**.

Let $`\widetilde{\Gamma}^\circ := \pi^{-1}(\Gamma^\circ) \subset (\widetilde{X} \setminus \widetilde{Z})(\mathbb{R})`$ and let $`\overline{\widetilde{\Gamma}}`$ be its compact closure in $`\widetilde{X}(\mathbb{R})`$.

> **Lemma 2.4 (Real-Locus Pole Elimination).**
> *Let $`D := P(\pi^*\omega_0)_{\mathrm{red}} \subset \widetilde{Z}`$ be the reduced polar divisor of $`\pi^*\omega_0`$ on $`\widetilde{X}`$. Then $`D(\mathbb{R}) \cap \overline{\widetilde{\Gamma}} = \emptyset`$.*

*Proof.* On $`(\overline{X}_Q \setminus Z)(\mathbb{R}) \subset X_Q^\circ(\mathbb{R})`$, $`t \ne 1`$ and $`t \ne \alpha^2 + \beta^2`$, so $`\Gamma^\circ`$ is open-and-closed in $`(\overline{X}_Q \setminus Z)(\mathbb{R})`$. Since π is an ℝ-isomorphism over $`\overline{X}_Q \setminus Z`$, $`\widetilde{\Gamma}^\circ`$ is a union of connected components of $`(\widetilde{X} \setminus \widetilde{Z})(\mathbb{R})`$.

Suppose for contradiction that there exists $`q \in D(\mathbb{R}) \cap \overline{\widetilde{\Gamma}}`$. Let $`E_{a_1}, \dots, E_{a_r}`$ be the ℚ-irreducible components of $`\widetilde{Z}`$ passing through <i>q</i>, with $`E_{a_1} \subset D`$. Because each $`E_{a_j}`$ is **smooth over ℚ**, its geometric irreducible components over ℂ are pairwise disjoint; thus no non-real complex-conjugate pair of geometric branches of $`E_{a_j}`$ can intersect at the real point <i>q</i>. Hence each $`E_{a_j}`$ is smooth over ℝ at <i>q</i>, and their intersections are transverse over ℝ. Choose local real-analytic coordinates $`(z_1, \dots, z_n)`$ centered at <i>q</i> in an open cube $`B_\varepsilon = (-\varepsilon, \varepsilon)^n \subset \widetilde{X}(\mathbb{R})`$ such that $`\widetilde{Z}(\mathbb{R}) \cap B_\varepsilon = \lbrace z_1 \cdots z_r = 0\rbrace`$ with $`E_{a_1} \cap B_\varepsilon = \lbrace z_1 = 0\rbrace`$.

Since $`\mathrm{Supp}(\mathrm{div}_{\widetilde{X}}(\pi^*\omega_0)) \subseteq \widetilde{Z}`$, in these coordinates
```math
\pi^*\omega_0 = z_1^{k_1} \cdots z_r^{k_r} \cdot u(z)\, dz_1 \wedge \cdots \wedge dz_n, \qquad k_1, \dots, k_r \in \mathbb{Z}, \quad u(q) \ne 0,
```
with $`k_1 \le -1`$ because $`E_{a_1} \subset D`$. Shrinking $`\varepsilon > 0`$ so $`|u(z)| \ge c > 0`$ on $`B_\varepsilon`$, $`B_\varepsilon \setminus \widetilde{Z}(\mathbb{R})`$ consists of $`2^r`$ connected open real orthants $`\mathcal{O}_\eta = \lbrace z \in B_\varepsilon : \eta_j z_j > 0\text{ for }1 \le j \le r\rbrace`$ ($`\eta \in \lbrace\pm 1\rbrace^r`$). Because $`q \in \overline{\widetilde{\Gamma}}`$ and $`\widetilde{\Gamma}^\circ`$ is open-and-closed in $`(\widetilde{X} \setminus \widetilde{Z})(\mathbb{R})`$, $`\widetilde{\Gamma}^\circ`$ contains an entire orthant $`\mathcal{O}_\eta`$. By Tonelli's theorem,
```math
\int_{\Gamma^\circ} |\omega_0| = \int_{\widetilde{\Gamma}^\circ} |\pi^*\omega_0| \ge c \cdot (2\varepsilon)^{n-r} \prod_{j=1}^r \int_0^\varepsilon t^{k_j}\, dt = +\infty,
```
since $`k_1 \le -1`$, contradicting (2.5). ∎

Let $`U := \widetilde{X} \setminus D`$ (smooth quasi-projective of dimension <i>n</i> over ℚ) and $`\widetilde{Y} := (\widetilde{Z} \setminus D) \cap U = \bigcup_{i=1}^b Y_i`$, where $`Y_1, \dots, Y_b`$ are the ℚ-irreducible components of $`\widetilde{Z}`$ not contained in <i>D</i> (each smooth over ℚ, forming an SNC divisor on <i>U</i>). By Lemma 2.4, $`\overline{\widetilde{\Gamma}}`$ is a compact semialgebraic subset of $`U(\mathbb{R})`$. By Łojasiewicz's triangulation theorem (Bochnak–Coste–Roy, Theorem 9.2.1), triangulate the pair $`(\overline{\widetilde{\Gamma}}, \overline{\widetilde{\Gamma}} \cap \widetilde{Y}(\mathbb{R}))`$ compatibly with the boundary, and assign each top <i>n</i>-simplex the coefficient ±1 matching the orientation induced on the open domain $`\widetilde{\Gamma}^\circ`$ (without assuming $`\overline{\widetilde{\Gamma}}`$ is globally an oriented manifold; cancellations occur internally along codimension-1 faces inside $`\widetilde{\Gamma}^\circ`$, leaving a relative <i>n</i>-cycle $`[\overline{\widetilde{\Gamma}}] \in H_n(U(\mathbb{C}), \widetilde{Y}(\mathbb{C}); \mathbb{Q})`$ whose boundary lies strictly inside $`\widetilde{Y}(\mathbb{R})`$). In the relative de Rham complex computed using the smooth intersections of the boundary components, the regular closed top form $`\pi^*\omega_0`$ has zero pullback to every nonempty boundary stratum by dimension; it therefore defines a relative de Rham class with zero boundary cochains. Pairing with the relative cycle (using a piecewise smooth refinement) gives $`\int_{\Gamma^\circ} \omega_0 = \int_{[\overline{\widetilde{\Gamma}}]} \pi^*\omega_0`$.

### 2.4 Sum-of-Squares Affine Excision, Étale 2<sup><i>b</i></sup>-Cover, and Suspension

> **Lemma 2.5 (Affine Principalization, Suspension, and Frobenius Weights).**
> *There exist a smooth affine variety $`\widehat{U}`$ of pure dimension <i>n</i> over ℚ, a finite étale morphism $`\rho: \widehat{U} \to U'' \subset U`$ of degree 2<sup><i>b</i></sup> onto an affine open $`U'' \subset U`$ containing $`\overline{\widetilde{\Gamma}}`$, globally principal smooth divisors $`\widehat{Y}_i = \lbrace w_i = 0\rbrace \subset \widehat{U}`$ ($`w_i \in \mathcal{O}(\widehat{U})`$, $`i = 1, \dots, b`$) whose union $`\widehat{Y} = \bigcup_{i=1}^b \widehat{Y}_i`$ is SNC over ℚ, and a smooth affine variety $`Z_{\mathrm{susp}}`$ of dimension $`n + b`$ over ℚ with an algebraic idempotent $`\varepsilon`$ on $`H^*(Z_{\mathrm{susp}})`$ such that:*
> 1. *$`\int_{\Gamma^\circ} \omega_0 = 2^{-b} \int_{\widehat{\Gamma}} \rho^*(\pi^*\omega_0)`$ is a ℚ-multiple of a period of $`H^n(\widehat{U}, \widehat{Y})`$;*
> 2. *there is a compatible isomorphism (respecting saturated integral Betti lattices, mixed Hodge structures, de Rham comparison, and 2-adic étale Galois actions)*
>
>    $`\displaystyle H^n(\widehat{U}, \widehat{Y}) \xrightarrow{\ \sim\ } \varepsilon\, H^{n+b}(Z_{\mathrm{susp}})(b); \qquad (2.6)`$
>
> 3. *all geometric Frobenius weights of $`H^n_{\text{ét}}(\widehat{U}_{\overline{\mathbb{Q}}}, \widehat{Y}_{\overline{\mathbb{Q}}}; \mathbb{Q}_2)`$ lie in {0, 1, …, 2<i>n</i>}.*

*Proof.* Embed $`\widetilde{X} \hookrightarrow \mathbb{P}^N_\mathbb{Q}`$ with homogeneous coordinates $`[Z_0 : \dots : Z_N]`$ and very ample line bundle $`\mathcal{O}_{\widetilde{X}}(1)`$.

**Step 1 (Sum-of-squares affine excision away from $`\widetilde{X}(\mathbb{R})`$).**
- Set $`S_0 := Z_0^2 + \dots + Z_N^2 \in H^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(2))`$ and $`H_0 := \lbrace S_0 = 0\rbrace`$; then $`H_0(\mathbb{R}) = \emptyset`$ and $`\widetilde{X} \setminus H_0`$ is affine.
- Choose $`m_D \ge 1`$ large enough that $`\mathcal{O}_{\widetilde{X}}(m_D)(-D)`$ is globally generated over ℚ (Serre's Theorem A), pick globally generating sections $`h_1, \dots, h_r \in H^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(m_D)(-D))`$, and set $`F_D := \sum_{k=1}^r h_k^2 \in H^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(2m_D)(-2D))`$, $`H_D := \lbrace F_D = 0\rbrace`$. At every real point $`p \in \widetilde{X}(\mathbb{R})`$, $`F_D(p) > 0`$ in the canonically oriented real line $`\mathcal{O}_{\widetilde{X}}(m_D)(-D)^{\otimes 2}_p`$, so $`H_D(\mathbb{R}) = \emptyset`$. Moreover, $`F_D \cdot s_D^2 \in H^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(2m_D))`$ is a section of an ample line bundle with support $`D \cup H_D`$, so $`\widetilde{X} \setminus (D \cup H_D)`$ is affine.
- For each $`i \in \lbrace1, \dots, b\rbrace`$, choose $`m_i \ge 1`$ large enough that $`\mathcal{O}_{\widetilde{X}}(m_i)(-Y_i)`$ is globally generated **and** $`\mathcal{O}_{\widetilde{X}}(2m_i)(-2Y_i)`$ is ample over ℚ. Pick globally generating sections $`g_{i,1}, \dots, g_{i,r_i} \in H^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(m_i)(-Y_i))`$ and put $`F_i := \sum_{k=1}^{r_i} g_{i,k}^2 \in H^0(\widetilde{X}, \mathcal{O}_{\widetilde{X}}(2m_i)(-2Y_i))`$, $`H_i := \lbrace F_i = 0\rbrace`$. Again $`H_i(\mathbb{R}) = \emptyset`$, and since $`\mathcal{O}_{\widetilde{X}}(2m_i)(-2Y_i)`$ is ample, $`\widetilde{X} \setminus H_i`$ is affine.

Define $`U'' := (\widetilde{X} \setminus H_0) \cap (\widetilde{X} \setminus (D \cup H_D)) \cap \bigcap_{i=1}^b (\widetilde{X} \setminus H_i) \subset U`$. Because $`\widetilde{X}`$ is separated, $`U''`$ is a finite intersection of affine opens, hence **smooth and affine** of pure dimension <i>n</i> over ℚ, with $`U''(\mathbb{R}) = U(\mathbb{R}) \supset \overline{\widetilde{\Gamma}}`$. For each $`i = 1, \dots, b`$, the regular function $`f_i := (F_i \cdot s_{Y_i}^2)/S_0^{m_i} \in \mathcal{O}(U'')`$ satisfies $`\mathrm{div}_{U''}(f_i) = 2(Y_i \cap U'')`$, and near any point $`p \in U''(\mathbb{R})`$ with local real equation $`z = 0`$ for <i>Y</i><sub><i>i</i></sub> (or $`z = 1`$ off <i>Y</i><sub><i>i</i></sub>), $`f_i = u \cdot z^2`$ with $`u(p) > 0`$.

**Step 2 (Finite étale 2<sup><i>b</i></sup>-cover).** Cover $`U''`$ by Zariski-open affines $`\lbrace V_\alpha\rbrace`$ on which each $`Y_i \cap V_\alpha = \lbrace z_{i,\alpha} = 0\rbrace`$ is principal, so $`f_i = u_{i,\alpha} z_{i,\alpha}^2`$ with $`u_{i,\alpha} \in \mathcal{O}(V_\alpha)^\times`$. Gluing $`\mathrm{Spec}\,\mathcal{O}(V_\alpha)[\tilde{w}_1, \dots, \tilde{w}_b]/(\tilde{w}_i^2 - u_{i,\alpha})`$ along $`\tilde{w}_{i,\beta} = (z_{i,\alpha}/z_{i,\beta})\tilde{w}_{i,\alpha}`$ yields a **finite étale morphism** $`\rho: \widehat{U} \to U''`$ of degree 2<sup><i>b</i></sup> over ℚ. Thus $`\widehat{U}`$ is **smooth affine** of pure dimension <i>n</i> over ℚ, and $`w_i := \tilde{w}_{i,\alpha} z_{i,\alpha}`$ glue to global regular functions $`w_1, \dots, w_b \in \mathcal{O}(\widehat{U})`$ with $`w_i^2 = \rho^*(f_i)`$ and $`\mathrm{div}_{\widehat{U}}(w_i) = \rho^*(Y_i \cap U'') =: \widehat{Y}_i`$. Since $`\rho`$ is finite étale, $`\widehat{Y} := \bigcup_{i=1}^b \widehat{Y}_i`$ is SNC over ℚ with each divisor $`\widehat{Y}_i`$ smooth, reduced, and principal, possibly disconnected.

Because $`u_{i,\alpha}(p) > 0`$ at every real point $`p \in V_\alpha(\mathbb{R})`$ (including points on $`Y_i(\mathbb{R})`$), $`\rho|_{\widehat{U}(\mathbb{R})} : \widehat{U}(\mathbb{R}) \to U''(\mathbb{R})`$ is an unramified 2<sup><i>b</i></sup>-sheeted real covering space. The same triangulated chain lies in $`U''`$ and defines a class <i>C</i> relative to $`\widetilde{Y} \cap U''`$. Summing all lifts of each simplex gives the transfer for the covering of pairs, with $`\rho_* \mathrm{Tr}_\rho(C) = 2^b C`$. This produces a compact relative <i>n</i>-cycle $`\widehat{\Gamma} := \mathrm{Tr}_\rho(C) \in H_n(\widehat{U}(\mathbb{C}), \widehat{Y}(\mathbb{C}); \mathbb{Q})`$ (requiring no orientability hypothesis on $`\widehat{U}(\mathbb{R}) \to U''(\mathbb{R})`$) such that $`\int_{\widehat{\Gamma}} \rho^*(\pi^*\omega_0) = 2^b \int_{\Gamma^\circ} \omega_0`$, proving (1).

**Step 3 (Kaliman–Zaidenberg affine suspension).** Over $`\widehat{U}`$, define the affine ℚ-variety
```math
Z_{\mathrm{susp}} := \left\lbrace(p, u_1, v_1, \dots, u_b, v_b) \in \widehat{U} \times \mathbb{A}^{2b}_\mathbb{Q} \;:\; u_i v_i = w_i(p) \text{ for } i = 1, \dots, b\right\rbrace.
```
At any point where $`u_i = v_i = 0`$ for <i>i</i> ∈ <i>I</i>, we have $`w_i = 0`$ (<i>i</i> ∈ <i>I</i>), and the SNC transversality of $`\lbrace w_i = 0\rbrace`$ implies linear independence of $`\lbrace dw_i\rbrace_{i \in I}`$, so the Jacobian of $`\lbrace u_i v_i - w_i\rbrace`$ has full rank <i>b</i> everywhere; hence $`Z_{\mathrm{susp}}`$ is **smooth affine** of dimension $`n + b`$ over ℚ. Let $`e_i: Z_{\mathrm{susp}} \to Z_{\mathrm{susp}}`$ be the commuting algebraic retractions replacing $`(u_i, v_i)`$ by $`(1, w_i)`$, and set $`\varepsilon := \prod_{i=1}^b (1 - e_i^*)`$. Writing $`Z^\circ := \lbrace u_1 \cdots u_b \ne 0\rbrace \cong \widehat{U} \times \mathbb{G}_m^b`$ and $`Z_{\widehat{Y}} := Z_{\mathrm{susp}} \times_{\widehat{U}} \widehat{Y}`$, we verify the exact argument of *Algebraic independence of odd zeta values*, Lemma 3.3, that both natural arrows
```math
\varepsilon H^{n+b}(Z_{\mathrm{susp}}) \xleftarrow{\ \sim\ } \varepsilon H^{n+b}(Z_{\mathrm{susp}}, Z_{\widehat{Y}}) \xrightarrow{\ \sim\ } \varepsilon H^{n+b}(Z^\circ, Z^\circ \cap Z_{\widehat{Y}}) \qquad (2.7)
```
are isomorphisms on integral Betti cohomology (and hence compatibly across mixed Hodge structures, de Rham cohomology, and 2-adic étale cohomology):
- *Left arrow:* Over any nonempty intersection of components of $`\widehat{Y}`$, choose one vanishing equation $`w_i = 0`$. On the fiber $`\lbrace u_i v_i = 0\rbrace`$, contracting $`(u_i, v_i)`$ linearly to $`(0, 0)`$ and then sliding <i>u</i><sub><i>i</i></sub> to 1 shows <i>e</i><sub><i>i</i></sub> is homotopic to the identity over that intersection; thus $`1 - e_i^*`$ vanishes on the corresponding summand (with <i>i</i> possibly depending on the intersection). The product $`\varepsilon`$ therefore vanishes on the entire <i>E</i><sub>1</sub>-page of the closed-cover spectral sequence of $`Z_{\widehat{Y}}`$, whence $`\varepsilon H^*(Z_{\widehat{Y}}) = 0`$.
- *Right arrow:* Compare derived direct images to $`\widehat{U}`$ of the two relative cochain complexes. Off $`\widehat{Y}`$ they coincide. On a small polydisk centered at a point of $`\widehat{Y}`$, take the vanishing <i>w</i><sub><i>i</i></sub> (<i>i</i> ∈ <i>I</i>) as part of a local coordinate system and trivialize the remaining factors ($`j \notin I`$) by <i>u</i><sub><i>j</i></sub>. Sending $`(u_i, v_i, w_i) \mapsto (a u_i, a v_i, a^2 w_i)`$ for <i>i</i> ∈ <i>I</i> as $`a \in [0, 1]`$ decreases to 0 (keeping <i>u</i><sub><i>j</i></sub> fixed and setting $`v_j = w_j / u_j`$ for $`j \notin I`$) contracts $`(Z_{\mathrm{susp}}, Z_{\widehat{Y}})`$ into $`Z_{\widehat{Y}}`$; on $`(Z^\circ, Z^\circ \cap Z_{\widehat{Y}})`$, contracting the base coordinates $`w_i \mapsto a^2 w_i`$ (<i>i</i> ∈ <i>I</i>) while keeping all <i>u</i><sub><i>k</i></sub> fixed ($`v_k = w_k/u_k`$) contracts the pair into $`Z^\circ \cap Z_{\widehat{Y}}`$. Hence both relative direct images have zero stalks along $`\widehat{Y}`$, giving the right isomorphism.

Finally, on $`(Z^\circ, Z^\circ \cap Z_{\widehat{Y}}) \cong (\widehat{U}, \widehat{Y}) \times \mathbb{G}_m^b`$, each $`1 - e_i^*`$ kills $`H^0(\mathbb{G}_m)`$ and is the identity on $`H^1(\mathbb{G}_m) = \mathbb{Z}(-1)`$, so Künneth gives $`\varepsilon H^{n+b}(Z^\circ, Z^\circ \cap Z_{\widehat{Y}}) \cong H^n(\widehat{U}, \widehat{Y})(-b)`$. Twisting by $`\mathbb{Q}(b)`$ yields (2.6).

**Step 4 (Frobenius weight bound via Deligne's Weil I).** By Nagata compactification and Hironaka's embedded resolution over ℚ (with centers supported strictly outside the smooth SNC locus $`\widehat{U}`$), choose a smooth projective compactification $`\overline{\widehat{U}}`$ of $`\widehat{U}`$ of dimension <i>n</i> over ℚ such that $`D_{\mathrm{bdy}} \cup \overline{\widehat{Y}}`$ is SNC over ℚ ($`D_{\mathrm{bdy}} := \overline{\widehat{U}} \setminus \widehat{U}`$). Spread $`(\overline{\widehat{U}}, D_{\mathrm{bdy}}, \overline{\widehat{Y}})`$ to a smooth proper model with relative SNC divisor over $`\mathbb{Z}[1/N]`$ ($`N \ge 1`$), and let $`p \nmid 2N`$ be an odd prime of good reduction. In the Galois-equivariant exact sequence
```math
H^{n-1}_{\text{ét}}(\widehat{Y}_{\overline{\mathbb{Q}}}, \mathbb{Q}_2) \longrightarrow H^n_{\text{ét}}(\widehat{U}_{\overline{\mathbb{Q}}}, \widehat{Y}_{\overline{\mathbb{Q}}}; \mathbb{Q}_2) \longrightarrow H^n_{\text{ét}}(\widehat{U}_{\overline{\mathbb{Q}}}, \mathbb{Q}_2): \qquad (2.8)
```
- In the Gysin spectral sequence for $`\widehat{U} = \overline{\widehat{U}} \setminus D_{\mathrm{bdy}}`$, the <i>E</i><sub>1</sub>-terms contributing to $`H^n_{\text{ét}}(\widehat{U}_{\overline{\mathbb{Q}}}, \mathbb{Q}_2)`$ are $`\bigoplus_{|I|=r} H^{n-r}_{\text{ét}}(D_I, \mathbb{Q}_2)(-r)`$ ($`0 \le r \le n`$). By Deligne's Weil I (1974), $`H^{n-r}_{\text{ét}}(D_I, \mathbb{Q}_2)`$ is pure of weight $`n - r`$, so twisting by $`(-r)`$ gives weight $`n + r \in [n, 2n]`$.
- In the Mayer–Vietoris spectral sequence for $`\widehat{Y} = \bigcup_{i=1}^b \widehat{Y}_i`$, the <i>E</i><sub>1</sub>-terms contributing to $`H^{n-1}_{\text{ét}}(\widehat{Y}_{\overline{\mathbb{Q}}}, \mathbb{Q}_2)`$ are $`\bigoplus_{|J|=s} H^{n-s}_{\text{ét}}(\widehat{Y}_J, \mathbb{Q}_2)`$ ($`1 \le s \le n`$). By the same Gysin spectral sequence on each stratum $`\widehat{Y}_J = \overline{\widehat{Y}}_J \setminus D_{\mathrm{bdy}, J}`$, every Frobenius eigenvalue has weight in $`[n - s, 2(n - s)] \subseteq [0, 2n - 2]`$.

By exactness of (2.8), all geometric Frobenius weights of $`H^n_{\text{ét}}(\widehat{U}_{\overline{\mathbb{Q}}}, \widehat{Y}_{\overline{\mathbb{Q}}}; \mathbb{Q}_2)`$ lie in {0, 1, …, 2<i>n</i>}, proving (3). ∎

**Completion of the Proof of Theorem 2.1.** Setting $`M_Q := M'_{a_d}(-1) \oplus \varepsilon H^{n+b}(Z_{\mathrm{susp}})(b)`$ (defined over ℚ!), Lemma 2.5 and the induction hypothesis give $`T^{n-1} m(Q) = T^{n-1} m(a_d) + \frac{1}{2}(2i)^{n-1} \cdot 2^{-b} \int_{\widehat{\Gamma}} \rho^*(\pi^*\omega_0)`$ as a ℚ(<i>i</i>)-linear combination of entries of $`c_{M_Q}^{-1}`$, with all geometric Frobenius weights of <i>M</i><sub><i>Q</i></sub> in {0, 1, …, 2<i>n</i>}. Twisting by $`\mathbb{Q}(-1)`$ shifts all weights to {2, 3, …, 2<i>n</i> + 2}. ∎

---

## 3. Uniform Geometric Construction and Non-Splitting of <i>E</i><sub><i>m</i></sub> over ℚ(<i>i</i>)

Fix <i>m</i> := <i>n</i> + 1 ≥ 2 and set <i>K</i> := ℚ(<i>i</i>). Define the ordinary point $`z_m \in K \setminus \lbrace0, 1\rbrace`$ and target polylogarithm value Λ<sub><i>m</i></sub> by
```math
z_m := \begin{cases} -1 & \text{if } m \ge 3 \text{ is odd}, \cr i & \text{if } m \ge 2 \text{ is even}, \end{cases} \qquad \Lambda_m := \mathrm{Li}_m(z_m). \qquad (3.1)
```

**Lemma 3.1 (Relation between Λ<sub><i>m</i></sub> and $`\zeta(m)`$ / $`L(\chi_{-4}, m)`$).**
1. *For every odd <i>m</i> ≥ 3, $`\mathrm{Li}_m(-1) = -(1 - 2^{1-m})\zeta(m)`$, a nonzero rational multiple of $`\zeta(m)`$.*
2. *For every even $`m = 2k \ge 2`$,*

   $`\displaystyle \mathrm{Li}_m(i) = q_m T^m + i \, L(\chi_{-4}, m), \qquad q_m := \frac{2^{-m}(1 - 2^{1-m}) B_m}{2 \cdot m!} \in \mathbb{Q}^\times, \qquad (3.2)`$

   *where <i>B</i><sub><i>m</i></sub> is the <i>m</i>-th Bernoulli number.*

*Proof.* (1) $`\mathrm{Li}_m(-1) = \sum_{r=1}^\infty \frac{(-1)^r}{r^m} = 2\sum_{s=1}^\infty \frac{1}{(2s)^m} - \zeta(m) = -(1 - 2^{1-m})\zeta(m)`$. (2) Splitting $`\mathrm{Li}_m(i) = \sum_{r=1}^\infty \frac{i^r}{r^m}`$ into even and odd indices gives $`\mathrm{Li}_m(i) = -2^{-m}(1 - 2^{1-m})\zeta(m) + i L(\chi_{-4}, m)`$. Substituting $`\zeta(2k) = \frac{(-1)^{k+1} B_{2k}(2\pi)^{2k}}{2(2k)!} = -\frac{B_{2k}}{2(2k)!} T^{2k}`$ yields (3.2). ∎

> **Proposition 3.2 (Compatibly Presented Non-Split Extension <i>E</i><sub><i>m</i></sub> over <i>K</i> = ℚ(<i>i</i>)).**
> *For every integer <i>m</i> ≥ 2, there exists a 2-dimensional compatibly presented system <i>E</i><sub><i>m</i></sub> over <i>K</i> = ℚ(<i>i</i>) sitting in a compatible short exact sequence*
>
> $`\displaystyle 0 \longrightarrow \mathbb{Q}(0) \longrightarrow E_m \longrightarrow \mathbb{Q}(-m) \longrightarrow 0 \qquad (3.3)`$
>
> *such that:*
> 1. *In adapted Betti and de Rham bases $`(e_0^B, e_m^B)`$ and $`(e_0^{\mathrm{dR}}, e_m^{\mathrm{dR}})`$, the comparison matrix $`c_{E_m}^{-1}`$ is*
>
>    $`\displaystyle c_{E_m}^{-1} = \begin{pmatrix} 1 & \Lambda_m \cr 0 & T^m \end{pmatrix}; \qquad (3.4)`$
>
> 2. *the 2-adic étale realization $`E_{m,\text{ét}}`$ is a **non-split** <i>G</i><sub><i>K</i></sub>-extension of $`\mathbb{Q}_2(-m)`$ by $`\mathbb{Q}_2(0)`$.*
> 3. *Consequently, the identity component $`G_2(E_m)^\circ \subset \mathrm{GL}_2(\mathbb{Q}_2)`$ of the Zariski closure of the <i>G</i><sub><i>K</i></sub>-image is the 2-dimensional affine group*
>
>    $`\displaystyle G_2(E_m)^\circ = \mathbb{G}_a \rtimes \mathbb{G}_m = \left\lbrace\begin{pmatrix} 1 & t \cr 0 & \lambda \end{pmatrix} : \lambda \in \mathbb{G}_m, \ t \in \mathbb{G}_a\right\rbrace, \qquad \text{so } X_0 := \begin{pmatrix} 0 & 1 \cr 0 & 0 \end{pmatrix} \in \mathrm{Lie}\big(G_2(E_m)^\circ\big). \qquad (3.5)`$
>

*Proof.*

**Step 1 (Direct geometric construction via Dupont–Fresán for both parities).** Put $`z := z_m \in \lbrace-1, i\rbrace`$ and $`d := \mathrm{ord}(z) \in \lbrace2, 4\rbrace`$. Because $`z \in K \setminus \lbrace0, 1\rbrace`$ is an **ordinary** point, we use the explicit affine polylogarithm realization of C. Dupont and J. Fresán (*A construction of the polylogarithm motive*, Definition 1.2, Theorems 1.3, 3.3, 3.4 and 3.9, Proposition 3.8, and eq. (1.2)) over <i>K</i> = ℚ(<i>i</i>): consider the smooth affine ambient variety
```math
X_z := \mathbb{A}^m_K \setminus \lbrace1 - z t_1 \cdots t_m = 0\rbrace
```
relative to the boundary divisor $`B_z \subset X_z`$ cut out by the $`2m`$ coordinate hyperplanes $`\lbrace t_j = 0\rbrace`$ and $`\lbrace t_j = 1\rbrace`$ ($`1 \le j \le m`$) restricted to <i>X</i><sub><i>z</i></sub>. Because $`z \ne 1`$, the hypersurface $`\lbrace1 - z t_1 \cdots t_m = 0\rbrace`$ avoids $`(1, \dots, 1)`$ and meets all faces transversely; thus the components of <i>B</i><sub><i>z</i></sub> are **globally principal and have strict normal crossings** on <i>X</i><sub><i>z</i></sub>. Applying the exact Kaliman–Zaidenberg affine suspension of Lemma 2.5 (Step 3) directly to $`(X_z, B_z)`$ realizes $`H^m(X_z, B_z)`$ as a compatible direct summand $`\varepsilon H^{3m}(Z_z)(2m)`$ of a smooth affine variety over <i>K</i>.

By Dupont–Fresán (Theorems 1.3, 3.3, 3.4, 3.9 and Proposition 3.8), the motivic polylogarithm $`\mathrm{Pol}_m(z)`$ is realized by $`H^m(X_z, B_z)`$ in $`\mathrm{MT}(K)`$ of rank $`m + 1`$ whose period matrix (taking the branch $`\log z = a T`$ with $`a = \frac{1}{2}`$ for <i>z</i> = −1 and $`a = \frac{1}{4}`$ for <i>z</i> = <i>i</i>) has top row $`(1, \mathrm{Li}_1(z), \dots, \mathrm{Li}_m(z))`$ and lower $`m \times m`$ block $`\exp(a N)\,\mathrm{diag}(T, T^2, \dots, T^m)`$ (where $`N(e_{r+1}^B) = e_r^B`$ for $`1 \le r \le m - 1`$), and whose quotient $`\mathrm{Pol}_m(z) / \mathbb{Q}(0)`$ is isomorphic in $`\mathrm{MT}(K)`$ to $`\mathrm{Sym}^{m-1}(\mathcal{K}_z)(-1)`$, where $`\mathcal{K}_z = H^1(\mathbb{G}_{m,K}, \lbrace1, z\rbrace)`$ is the Kummer 1-motive of <i>z</i>.

For the étale comparison here we apply [2, Lemma 3.1] on the finite diagram of <i>X</i><sub><i>z</i></sub> and all nonempty intersections of its coordinate faces. All are smooth separated schemes over <i>K</i>. The relative complex is computed by the augmented closed-cover complex of these faces, shifted to give relative cohomology; comparison on the diagram before totalization identifies the motivic étale realization with the geometric relative group, including its extension data. The suspension isomorphism uses pullbacks of pairs and external products and is compatible with these comparisons.

Since $`z^d = 1`$ ($`d = 2`$ or 4), the algebraic map $`[d]: (\mathbb{G}_{m,K}, \lbrace1, z\rbrace) \to (\mathbb{G}_{m,K}, \lbrace1\rbrace)`$ ($`u \mapsto u^d`$) induces a **compatible rational splitting** $`\frac{1}{d}[d]^*: \mathbb{Q}(-1) \to \mathcal{K}_z`$ across Betti, de Rham, and 2-adic étale cohomology. Consequently, $`\mathrm{Pol}_m(z)/\mathbb{Q}(0) \cong \bigoplus_{r=1}^m \mathbb{Q}(-r)`$ splits compatibly with rational coefficients over <i>K</i>. (On the free integral Betti lattices we take saturated intersections and quotient lattices to form the compatible subquotient, as in §8.1 of *Monodromy and algebraic relations among periods*; note that the rational Kummer splitting at $`d = 2, 4`$ does not assert an integral splitting at 2.) Explicitly, in Betti coordinates, left multiplication by $`\mathrm{diag}(1, \exp(-a N))`$ fixes the top row and turns the lower $`m \times m`$ block into $`\mathrm{diag}(T, T^2, \dots, T^m)`$; in the quotient, the highest Hodge line is the image of the last de Rham column, hence matches the top Tate summand $`\mathbb{Q}(-m)`$ after splitting. Pulling back this top summand $`\mathbb{Q}(-m) \hookrightarrow \mathrm{Pol}_m(z)/\mathbb{Q}(0)`$ yields the 2-dimensional compatible subobject $`E_m \subset \mathrm{Pol}_m(z)`$ sitting in (3.3) with period matrix (3.4).

**Step 2 (Unified non-splitting in $`\mathrm{MHS}_\mathbb{R}`$ and detection in 2-adic étale cohomology over <i>K</i> = ℚ(<i>i</i>)).** A real mixed Hodge structure extension $`0 \to \mathbb{R}(0) \to E_\mathbb{R} \to \mathbb{R}(-m) \to 0`$ with comparison matrix $`\begin{pmatrix} 1 & \Lambda_m \cr 0 & T^m \end{pmatrix}`$ splits over ℝ if and only if there exists $`\lambda \in \mathbb{R}`$ such that the real Betti vector $`\lambda e_0^B + e_m^B`$ spans $`F^m E_{\mathrm{dR}}(\mathbb{C}) = \mathbb{C}\cdot(\Lambda_m e_0^B + T^m e_m^B)`$, i.e., if and only if $`\Lambda_m / T^m \in \mathbb{R}`$.
- For odd <i>m</i> ≥ 3 (<i>z</i> = −1): by Lemma 3.1(1), $`\Lambda_m = -(1 - 2^{1-m})\zeta(m) \in \mathbb{R}_{<0}`$, while $`T^m = (2\pi i)^m \in i\mathbb{R}^\times`$, so $`\mathrm{Im}(\Lambda_m / T^m) \ne 0`$.
- For even <i>m</i> ≥ 2 (<i>z</i> = <i>i</i>): $`T^m = (-1)^{m/2}(2\pi)^m \in \mathbb{R}^\times`$, while by Lemma 3.1(2), $`\mathrm{Im}(\Lambda_m) = L(\chi_{-4}, m) = \sum_{s=0}^\infty \frac{(-1)^s}{(2s+1)^m} > 1 - 3^{-m} > 0`$, so $`\mathrm{Im}(\Lambda_m / T^m) \ne 0`$.

Therefore, in **both** parities, <i>E</i><sub><i>m</i></sub> is non-split in $`\mathrm{MHS}_\mathbb{R}`$, hence defines a **nonzero** rational motivic extension class $`[E_m^\vee] \in \mathrm{Ext}^1_{\mathrm{MT}(K)}(\mathbb{Q}(0), \mathbb{Q}(m)) \cong B \otimes_\mathbb{Z} \mathbb{Q}`$, where $`B := H^1_{\mathrm{mot}}(K, \mathbb{Z}(m))`$.

Apply [3, Lemma 4.3] with $`F = \mathbb{Q}`$, $`F_0 = F(i) = K`$, and Tate index <i>m</i> ≥ 2. For both parities this gives an injection
```math
H^1_{\mathrm{mot}}(K, \mathbb{Q}(m)) \otimes_\mathbb{Q} \mathbb{Q}_2 \longrightarrow H^1(G_K, \mathbb{Q}_2(m)).
```
The standard identification of mixed Tate extensions with rational motivic cohomology and the compatibility in [2, Lemma 3.1 and Appendix A] identify the image of $`[E_m^\vee]`$ with the class of the dual étale extension $`E_{m,\text{ét}}^\vee`$. The nonzero class stays nonzero under scalar extension to ℚ<sub>2</sub>, proving (2). For completeness, the core steps of this detection argument for the single class are:
- *Finite generation of <i>B</i>:* Following [3, proof of Lemma 4.3, steps (1)–(4)] (including the integral vanishing in step (3)), in the Friedlander–Suslin spectral sequence the term at $`(1-m, -m)`$ has outgoing targets of motivic degree $`2r`$ and incoming sources of degree $`2 - 2r`$ for $`r \ge 2`$. These vanish over the totally imaginary field <i>K</i>, so <i>B</i> survives to $`E_\infty`$ and is a subquotient of $`K_{2m-1}(K)`$. Quillen localization gives a surjection $`K_{2m-1}(\mathcal{O}_K) \twoheadrightarrow K_{2m-1}(K)`$ because $`\bigoplus_{\mathfrak{p}} K_{2m-2}(\kappa(\mathfrak{p})) = 0`$ in positive even degree $`2m - 2 \ge 2`$; since $`K_{2m-1}(\mathcal{O}_K)`$ is finitely generated, so is <i>B</i>.
- *Reduction modulo $`2^a`$:* For every $`a \ge 1`$, the Bockstein sequence for $`0 \to \mathbb{Z}(m) \xrightarrow{2^a} \mathbb{Z}(m) \to \mathbb{Z}/2^a(m) \to 0`$ and the Beilinson–Lichtenbaum / Voevodsky Bloch–Kato isomorphism yield an injection $`B / 2^a B \hookrightarrow H^1_{\mathrm{mot}}(K, \mathbb{Z}/2^a(m)) \xrightarrow{\sim} H^1(G_K, \mathbb{Z}/2^a(m))`$.
- *Non-vanishing in $`H^1(G_K, \mathbb{Q}_2(m))`$:* Clear denominators in $`[E_m^\vee] \in B \otimes_\mathbb{Z} \mathbb{Q} \setminus \lbrace0\rbrace`$ to get $`c \in B`$ of infinite order. By [2, Lemma 3.1 and Appendix A], its 2-adic étale realization lifts to a class represented by a continuous cocycle in $`H^1(G_K, \mathbb{Z}_2(m))`$ whose reduction modulo $`2^a`$ agrees with the étale image of $`c \bmod 2^a`$. If $`c_{\text{ét}} = \delta(v)`$ with $`v \in \mathbb{Q}_2(m)`$, pick $`h \ge 0`$ with $`2^h v \in \mathbb{Z}_2(m)`$; then $`2^h c`$ vanishes modulo $`2^a`$ for every $`a \ge 1`$, forcing $`2^h c \in \bigcap_{a \ge 1} 2^a B`$, which for finitely generated <i>B</i> consists solely of odd-order torsion — contradiction.

Hence $`E_{m,\text{ét}}^\vee`$ — and therefore $`E_{m,\text{ét}}`$ — is a **non-split** <i>G</i><sub><i>K</i></sub>-extension, proving (2).

**Step 3 (Identification of $`G_2(E_m)^\circ`$).** From (3.3), $`G_2(E_m)^\circ \subseteq \mathbb{G}_a \rtimes \mathbb{G}_m = \left\lbrace\begin{pmatrix} 1 & t \cr 0 & \lambda \end{pmatrix}\right\rbrace`$. Since $`\chi_{\mathrm{cyc}}^{-m}(G_K) \subset \mathbb{Q}_2^\times`$ is infinite, $`G_2(E_m)^\circ`$ surjects onto $`\mathbb{G}_m = \lbrace\mathrm{diag}(1, \lambda)\rbrace`$. The unipotent subgroup $`U_m := G_2(E_m)^\circ \cap \mathbb{G}_a`$ is a closed subgroup of $`\mathbb{G}_a`$ over ℚ<sub>2</sub> (characteristic 0), hence either {1} or $`\mathbb{G}_a`$. If $`U_m = \lbrace1\rbrace`$, then $`G_2(E_m)^\circ \cong \mathbb{G}_m`$ is a torus, so $`E_{m,\text{ét}}`$ splits on a finite-index open subgroup $`G_{K'} \subset G_K`$. By corestriction, restriction $`H^1(G_K, \mathbb{Q}_2(m)) \to H^1(G_{K'}, \mathbb{Q}_2(m))`$ is injective (as $`[K':K]`$ is invertible in ℚ<sub>2</sub>), contradicting (2). Thus $`U_m = \mathbb{G}_a`$ and $`G_2(E_m)^\circ = \mathbb{G}_a \rtimes \mathbb{G}_m`$, giving (3.5). ∎

---

## 4. Proof of Theorem 1 and Corollary 2

Fix an integer <i>n</i> ≥ 1, put <i>m</i> := <i>n</i> + 1 ≥ 2, and set <i>K</i> := ℚ(<i>i</i>). Suppose for contradiction that $`m(P_n)`$ is algebraic over $`F_n = \overline{\mathbb{Q}}(\pi, L_n)`$.

By Theorem 1.1 (equations (1.3) and (1.5)), Lemma 3.1, and Corollary 1.2:
- Every lower special value appearing in $`T^n m(P_n)`$ ($`\zeta(n+1-2j)`$ for even <i>n</i> and $`j \ge 1`$; $`i L(\chi_{-4}, n+1-2j)`$ for odd <i>n</i> and $`j \ge 1`$) already belongs to $`F_n = \overline{\mathbb{Q}}(\pi, L_n)`$ (via the finitely many lower witnesses $`P_k \in \mathbb{Z}[x_1, \dots, x_n]`$ for 1 ≤ <i>k</i> < <i>n</i>).
- The leading term of $`T^n m(P_n)`$ is a nonzero rational multiple of Λ<sub><i>m</i></sub> modulo <i>F</i><sub><i>n</i></sub> (for even <i>m</i> the correction is $`-\tilde{d}_{n,0} q_m T^m`$).

Therefore Λ<sub><i>m</i></sub> is algebraic over $`F_n = \overline{\mathbb{Q}}(\pi, L_n)`$. Pick finitely many nonzero polynomials $`Q_1, \dots, Q_r \in \mathbb{Z}[x_1, \dots, x_n] \setminus \lbrace0\rbrace`$ such that Λ<sub><i>m</i></sub> is algebraic over $`\overline{\mathbb{Q}}\big(T, T^n m(Q_1), \dots, T^n m(Q_r)\big)`$.

### Step 1: The Combined Compatibly Presented System <i>U</i> over <i>K</i> = ℚ(<i>i</i>)

Form the finite direct sum of compatibly presented systems over <i>K</i> = ℚ(<i>i</i>):
```math
U := E_m \;\oplus\; M_{\mathrm{rest}}, \qquad M_{\mathrm{rest}} := \mathbb{Q}(-1) \;\oplus\; \bigoplus_{\ell=1}^r M_{Q_\ell}(-1), \qquad (4.1)
```
where <i>E</i><sub><i>m</i></sub> is the 2-dimensional extension over <i>K</i> = ℚ(<i>i</i>) from Proposition 3.2, $`\mathbb{Q}(-1)`$ is the Tate line (weight 2, period $`T = 2\pi i`$), and each $`M_{Q_\ell}(-1)`$ is the base change to <i>K</i> = ℚ(<i>i</i>) of the system over ℚ from Theorem 2.1.

- **Weight property of $`M_{\mathrm{rest}}`$:** Every summand of $`M_{\mathrm{rest}}`$ has all geometric Frobenius weights in $`\lbrace2, 3, \dots, 2n + 2\rbrace`$.
- **Algebraic relation on $`c_U^{-1}`$:** By Theorem 2.1, <i>T</i> and every $`T^n m(Q_\ell)`$ are ℚ(<i>i</i>)-linear combinations of entries of $`c_{M_{\mathrm{rest}}}^{-1}`$. Hence Λ<sub><i>m</i></sub> is algebraic over the field $`L_{\mathrm{rest}} := \overline{\mathbb{Q}}\big(\text{entries of } c_{M_{\mathrm{rest}}}^{-1}\big)`$. Taking the minimal polynomial of Λ<sub><i>m</i></sub> over $`L_{\mathrm{rest}}`$ and clearing denominators by a polynomial in the entries of $`c_{M_{\mathrm{rest}}}^{-1}`$ that is nonzero at $`c_{M_{\mathrm{rest}}}^{-1}`$, we exploit the block-diagonal structure $`c_U^{-1} = \mathrm{diag}(c_{E_m}^{-1}, c_{M_{\mathrm{rest}}}^{-1})`$ (where the (0, 1)-entry <i>Z</i> of $`c_{E_m}^{-1}`$ is a distinct formal coordinate from the entries of $`c_{M_{\mathrm{rest}}}^{-1}`$) to obtain a $`\overline{\mathbb{Q}}`$-polynomial <i>R</i> in the matrix entries of $`c_U^{-1}`$ of the form

  $`\displaystyle R\big(Z,\, c_{M_{\mathrm{rest}}}^{-1}\big) = \sum_{k=0}^d A_k\big(c_{M_{\mathrm{rest}}}^{-1}\big)\, Z^k, \qquad d \ge 1, \quad A_d\big(c_{M_{\mathrm{rest}}}^{-1}\big) \ne 0, \quad R\big(c_U^{-1}\big) = 0. \qquad (4.2)`$


### Step 2: Frobenius Weight-Gap Separation via the Period Orbit Bound

Apply **Theorem 7.3 (Period Orbit Bound)** of OpenAI's *Monodromy and algebraic relations among periods* to the compatibly presented system <i>U</i> over <i>K</i> = ℚ(<i>i</i>): the identity component $`G_2(U)^\circ \subset \mathrm{GL}(U_{\text{ét}})`$ of the Zariski closure of the <i>G</i><sub><i>K</i></sub>-image descends in Betti coordinates to a connected ℚ-algebraic group $`G \subset \mathrm{GL}(U_B)`$, and
```math
R\big(g \cdot c_U^{-1}\big) = 0 \qquad \text{for all } g \in G(\mathbb{C}). \qquad (4.3)
```
Because <i>G</i> preserves the direct sum $`U_B = E_{m, B} \oplus M_{\mathrm{rest}, B}`$, we have ℚ-algebraic projections $`\pi_1: G \to \mathrm{GL}(E_{m, B})`$ and $`\pi_2: G \to \mathrm{GL}(M_{\mathrm{rest}, B})`$.

Choose a prime $`\mathfrak{p}`$ of <i>K</i> = ℚ(<i>i</i>) of residue characteristic $`p > 2`$ outside the finite exceptional sets for the representations and the weight bounds above, and let $`F_{\mathfrak{p}} \in G_2(U)(\mathbb{Q}_2)`$ be the image of a geometric Frobenius element at $`\mathfrak{p}`$. Since $`[G_2(U) : G_2(U)^\circ] < \infty`$, pick $`s \ge 1`$ such that $`\gamma := F_{\mathfrak{p}}^s \in G_2(U)^\circ(\mathbb{Q}_2)`$, and set $`q := N(\mathfrak{p})^s > 1`$.

By multiplicative Jordan decomposition in the linear algebraic group $`G_2(U)^\circ`$ over ℚ<sub>2</sub> (Borel, *Linear Algebraic Groups*, §4.4), the semisimple part $`\gamma^{\mathrm{ss}}`$ lies in $`G_2(U)^\circ(\mathbb{Q}_2)`$ and has the same eigenvalues as $`F_{\mathfrak{p}}^s`$ on every representation of $`G_2(U)^\circ`$. Let $`T_{\mathrm{ad}} := \mathrm{Ad}(\gamma^{\mathrm{ss}})`$ act on $`\mathrm{Lie}(G_2(U)^\circ)`$; it commutes with $`d\pi_1: \mathrm{Lie}(G_2(U)^\circ) \to \mathrm{Lie}(G_2(E_m)^\circ)`$ and $`d\pi_2: \mathrm{Lie}(G_2(U)^\circ) \to \mathrm{End}(M_{\mathrm{rest}, \text{ét}})`$.

1. **Zero $`q^{-m}`$-eigenspace on $`\mathrm{End}(M_{\mathrm{rest}, \text{ét}})`$:** Fix any embedding $`\iota: \overline{\mathbb{Q}}_2 \hookrightarrow \mathbb{C}`$. Every eigenvalue $`\alpha`$ of $`\gamma^{\mathrm{ss}}`$ on $`M_{\mathrm{rest}, \text{ét}}`$ satisfies $`|\iota(\alpha)| = q^{w/2}`$ for some integer $`w \in \lbrace2, 3, \dots, 2n + 2\rbrace`$. Hence every eigenvalue $`\alpha / \beta`$ of $`\mathrm{Ad}(\gamma^{\mathrm{ss}})`$ on $`\mathrm{End}(M_{\mathrm{rest}, \text{ét}})`$ satisfies

   $`\displaystyle \left|\iota\!\left(\frac{\alpha}{\beta}\right)\right| = q^{(w_1 - w_2)/2} \ge q^{\frac{2 - (2n + 2)}{2}} = q^{-n} > q^{-(n+1)} = q^{-m}. \qquad (4.4)`$

   Thus the $`q^{-m}`$-eigenspace of $`\mathrm{Ad}(\gamma^{\mathrm{ss}})`$ on $`\mathrm{End}(M_{\mathrm{rest}, \text{ét}})`$ is $`\lbrace0\rbrace`$. (This uses only the eigenvalues of $`\gamma^{\mathrm{ss}}`$, requiring no semisimplicity conjecture on <i>G</i><sub><i>K</i></sub>.)
2. **Lift of <i>X</i><sub>0</sub> from <i>E</i><sub><i>m</i></sub>:** Since $`\pi_1: G_2(U)^\circ \twoheadrightarrow G_2(E_m)^\circ`$ is surjective in characteristic 0, $`d\pi_1`$ is surjective and $`T_{\mathrm{ad}}`$-equivariant. On $`E_{m,\text{ét}}`$, $`\gamma^{\mathrm{ss}}`$ acts in an adapted basis as $`\mathrm{diag}(1, q^m)`$, so $`X_0 = \begin{pmatrix} 0 & 1 \cr 0 & 0 \end{pmatrix} \in \mathrm{Lie}(G_2(E_m)^\circ)`$ (Proposition 3.2(3)) satisfies $`\mathrm{Ad}(\gamma^{\mathrm{ss}})(X_0) = q^{-m} X_0`$. Because $`T_{\mathrm{ad}}`$ is semisimple, $`d\pi_1`$ surjects the $`q^{-m}`$-eigenspace of $`\mathrm{Lie}(G_2(U)^\circ)`$ onto that of $`\mathrm{Lie}(G_2(E_m)^\circ)`$, yielding $`\widetilde{X} \in \mathrm{Lie}(G_2(U)^\circ)`$ with $`T_{\mathrm{ad}}(\widetilde{X}) = q^{-m}\widetilde{X}`$ and $`d\pi_1(\widetilde{X}) = X_0`$.
3. **Vanishing on $`M_{\mathrm{rest}}`$:** By $`T_{\mathrm{ad}}`$-equivariance of $`d\pi_2`$ and (4.4), $`d\pi_2(\widetilde{X}) = 0`$.

### Step 3: Rational Descent and Contradiction

In Betti coordinates, the line $`\mathbb{Q}\cdot X_0 = \mathrm{Hom}_\mathbb{Q}(\mathbb{Q}(-m)_B, \mathbb{Q}(0)_B) \subset \mathrm{End}(E_{m, B})`$ is rational independently of any adapted splitting. Hence the ℚ-linear subspace
```math
\mathcal{W} := \left\lbrace Y \in \mathrm{Lie}(G) \;:\; d\pi_2(Y) = 0 \text{ and } d\pi_1(Y) \in \mathbb{Q} \cdot X_0 \right\rbrace \subset \mathrm{Lie}(G)
```
is defined over ℚ, and its base change $`\mathcal{W} \otimes_\mathbb{Q} \mathbb{Q}_2`$ contains $`\widetilde{X}`$ with $`d\pi_1(\widetilde{X}) = X_0 \ne 0`$. Thus there exists $`Y \in \mathcal{W}`$ such that $`d\pi_1(Y) = X_0`$ and $`d\pi_2(Y) = 0`$. Since $`Y^2 = 0`$, the exponential map produces a 1-parameter algebraic subgroup over ℚ:
```math
g(t) := \exp(t Y) = I + t Y = \mathrm{diag}\!\left(\begin{pmatrix} 1 & t \cr 0 & 1 \end{pmatrix},\; I_{M_{\mathrm{rest}}}\right) \in G(\mathbb{C}) \qquad \text{for all } t \in \mathbb{C}.
```

Left-multiplying $`c_U^{-1}`$ by $`g(t)`$ sends the (0, 1)-entry $`Z = \Lambda_m`$ of $`c_{E_m}^{-1}`$ to $`\Lambda_m + t T^m`$ while fixing every entry of $`c_{M_{\mathrm{rest}}}^{-1}`$ identically. By (4.3) and (4.2),
```math
0 = R\big(g(t) \cdot c_U^{-1}\big) = \sum_{k=0}^d A_k\big(c_{M_{\mathrm{rest}}}^{-1}\big) \cdot \big(\Lambda_m + t T^m\big)^k \qquad \text{for all } t \in \mathbb{C}.
```
As a polynomial in <i>t</i> ∈ ℂ, the coefficient of $`t^d`$ is $`A_d\big(c_{M_{\mathrm{rest}}}^{-1}\big) \cdot T^{md} \ne 0`$ (<i>d</i> ≥ 1), contradiction. Hence $`m(P_n)`$ is transcendental over $`F_n = \overline{\mathbb{Q}}(\pi, L_n)`$, proving Theorem 1 and Corollary 2. ∎

---

## 5. Reproducible Numerical Verification

The following tests use 85 digits of working precision. They compare (1.7) with the two versions of the closed forms for $`1 \le n \le 7`$, check the six displayed rows against exact rational coefficient lists, and evaluate the polylogarithm identities for $`2 \le m \le 8`$. The matrix check is an exact symbolic test of the lower block for these indices. Numerical residuals are not certified error bounds, and none of these tests verifies the motivic or transcendence arguments.

```python
import mpmath as mp, sympy as sp, math

mp.mp.dps = 85
x = sp.Symbol("x")
T = 2 * mp.pi * 1j

R = sp.Rational
rows = {
    1: ([2], [4]),
    2: ([7], [-28]),
    3: ([24, 1], [-192, 2]),
    4: ([62, R(14, 3)], [992, -R(56, 3)]),
    5: ([160, 20, R(3, 4)], [5120, -160, R(3, 2)]),
    6: ([381, 62, R(56, 15)], [-24384, 992, -R(224, 15)]),
}

for n in range(1, 8):
    A = sp.series((x / sp.sin(x))**n, x, 0, n + 1).removeO().expand()
    def f(u):
        if u <= mp.mpf("1e-32"):
            return mp.mpf(n) / 4
        return (1 - (1 + 2 * mp.sinh(u / 2)**2)**(-n)) / (2 * u * u)
    integral = mp.quad(f, [0, 0.1, 1, 5, mp.inf])
    val, scaled_val = mp.mpf(0), mp.mpc(0)
    raw, scaled = [], []
    for j in range((n + 1) // 2):
        r, p = n - 2 * j, n + 1 - 2 * j
        alpha = A.coeff(x, 2 * j)
        if n % 2 == 0:
            c = alpha * r * sp.Rational(2**p - 1, 2)
            ct = c * (-1)**(n // 2 + j) * (2**r)
            raw.append(c)
            scaled.append(ct)
            val += mp.mpf(c.p) / mp.mpf(c.q) * mp.zeta(p) / mp.pi**r
            scaled_val += mp.mpf(ct.p) / mp.mpf(ct.q) * (T**(2 * j)) * mp.zeta(p)
        else:
            d = alpha * r * (2**r)
            dt = d * (-1)**((n - 1) // 2 + j) * (2**r)
            raw.append(d)
            scaled.append(dt)
            L4 = mp.dirichlet(p, [0, 1, 0, -1])
            val += mp.mpf(d.p) / mp.mpf(d.q) * L4 / mp.pi**r
            scaled_val += mp.mpf(dt.p) / mp.mpf(dt.q) * (T**(2 * j)) * (1j * L4)
    print(f"n={n}: |err_m|={mp.nstr(abs(integral - val), 4)}, |err_T|={mp.nstr(abs(T**n * integral - scaled_val), 4)}")
    if n in rows:
        assert (raw, scaled) == rows[n]
    assert abs(integral - val) < mp.mpf("1e-55")
    assert abs(T**n * integral - scaled_val) < mp.mpf("1e-53")

for m in [2, 4, 6, 8]:
    q_m = (mp.mpf(2)**(-m)) * (1 - mp.mpf(2)**(1 - m)) * mp.bernoulli(m) / (2 * math.factorial(m))
    L4 = mp.dirichlet(m, [0, 1, 0, -1])
    print(f"m={m}: |Li_m(i) - (q_m T^m + i L4(m))| = {mp.nstr(abs(mp.polylog(m, 1j) - (q_m * T**m + 1j * L4)), 4)}")
    assert abs(mp.polylog(m, 1j) - (q_m * T**m + 1j * L4)) < mp.mpf("1e-70")

for m in range(2, 9):
    if m % 2:
        assert abs(mp.polylog(m, -1) + (1 - mp.mpf(2)**(1 - m)) * mp.zeta(m)) < mp.mpf("1e-70")
    a = R(1, 2) if m % 2 else R(1, 4)
    t = sp.Symbol("t")
    block = sp.Matrix(m, m, lambda r, c: t**(r + 1) * (a * t)**(c - r) / sp.factorial(c - r) if c >= r else 0)
    change = sp.Matrix(m, m, lambda r, c: (-a)**(c - r) / sp.factorial(c - r) if c >= r else 0)
    assert (change * block).applyfunc(sp.expand) == sp.diag(*[t**j for j in range(1, m + 1)])

print("All sample checks passed.")
```

---

## 6. Proposed Lean 4 Formalization

Target statement in `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean`, line 142):
```lean
theorem boyd_mahler_measure_strict_hierarchy_conjecture {n : ℕ} (hn : 1 ≤ n) :
    intLogMahlerSet n ⊂ intLogMahlerSet (n + 1)
```

### Candidate Dependencies to Verify
Before relying on `openai/math` modules, pin the exact library commit, inspect the theorem statements and typeclass hypotheses, and record `#print axioms` reports for all instantiated results:
- `OAI.NumberTheory.Transcendence.MixedTate.Dirichlet` and `OneKummer` for the one-variable case (use a distinct name for the 1-motive period field to avoid colliding with the Mahler field $`F_1 = \overline{\mathbb{Q}}(\pi, L_1)`$ in this paper).
- `OAI.NumberTheory.Transcendence.PeriodRelations` and `Deligne` for comparison, weight bounds, and orbit results.

### Two-Stage Formalization Plan
1. **Stage 1 (Case <i>n</i> = 1):**
   - `MahlerWitness.lean`: formalize <i>P</i><sub><i>n</i></sub> and Theorem 1.1 (beginning with $`m(P_1) = 2G/\pi`$).
   - `BoydCaseOne.lean`: combine Jensen's formula, $`m(P_1) = 2G/\pi`$, and a verified theorem implying transcendence of Catalan's constant <i>G</i> over a field containing π and all logarithms of positive algebraic numbers.
2. **Stage 2 (Full All-<i>n</i> Formalization):**
   - `MahlerPeriodSystem.lean`: formalize Theorem 2.1, including relative periods, suspension, and Frobenius weight bounds for arbitrary input polynomials.
   - `TargetExtension.lean`: formalize Proposition 3.2 via Dupont–Fresán's $`(X_z, B_z)`$ and the full-field 2-adic detection argument over ℚ(<i>i</i>).
   - `BoydStrictHierarchy.lean`: formalize Section 4 (Jordan decomposition on $`\gamma = F_{\mathfrak{p}}^s`$ + Frobenius weight gap + Theorem 7.3 orbit bound) to discharge `MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture` for all <i>n</i> ≥ 1.

---

## References

1. **OpenAI** (Dec. 9/11, 2026), *Monodromy and algebraic relations among periods*, `github.com/openai/math`, Theorem 7.3 and §8.1. [Manuscript directory](https://github.com/openai/math/tree/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026).
2. **OpenAI** (Dec. 11, 2026), *Algebraic independence of odd zeta values*, `github.com/openai/math`, §§3–4 and Appendix A. [Source](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex).
3. **D. Goel** (Dec. 2026), *Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field*, `hexagon:2612.01575v1`, §3.1 and Lemma 4.3. [Preprint](https://hexagonmath.org/pdf/2612.01575v1).
4. **C. Dupont and J. Fresán**, *A construction of the polylogarithm motive*, Definition 1.2, Theorems 1.3, 3.3, 3.4, 3.9, Proposition 3.8, and eq. (1.2). [Paper](https://arxiv.org/pdf/2305.00789).
5. **M. N. Lalín** (2006), *Mahler measure of some <i>n</i>-variable polynomial families*, J. Number Theory **116** (1), 102–139 (`doi:10.1016/j.jnt.2005.03.002`).
6. **D. W. Boyd** (1981), *Speculations concerning the range of Mahler's measure*, Canad. Math. Bull. **24** (4), 453–469 (`doi:10.4153/CMB-1981-069-5`).
7. **P. Deligne** (1974), *La conjecture de Weil I*, Publ. Math. IHÉS **43**, 273–307; *Théorie de Hodge III*, Publ. Math. IHÉS **44**, 5–77.
8. **A. Borel** (1974), *Stable real cohomology of arithmetic groups*, Ann. Sci. ÉNS **7**, 235–272; **E. M. Friedlander and A. Suslin** (2002), *The spectral sequence relating algebraic <i>K</i>-theory to motivic cohomology*, Ann. Sci. ÉNS **35**, 773–875.
9. **J. Kollár** (2007), *Lectures on Resolution of Singularities*, Annals of Mathematics Studies **166**, Theorem 3.35.
10. **Google DeepMind**, *Formal Conjectures*: `FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean`.
