# Boyd's Strict Hierarchy of Mahler Measures via Arithmetic Tensor Geometry

For an integer $`n \ge 1`$ let
```math
L_n := \left\lbrace m(P) : P \in \mathbb{Z}[x_1, \dots, x_n] \setminus \lbrace0\rbrace \right\rbrace \subset \mathbb{R}, \qquad m(P) = \int_{[0, 1]^n} \log |P(e^{2\pi i \theta_1}, \dots, e^{2\pi i \theta_n})|\,d\theta,
```
and let $`P_n(x_1, \dots, x_n, y) := y \prod_{j=1}^n (1 + x_j) + \prod_{j=1}^n (1 - x_j)`$ (Lalín's polynomial, $`n + 1`$ variables).

**Result (Lean 4).** For every $`n \ge 1`$, $`m(P_n)`$ is transcendental over $`\overline{\mathbb{Q}}(\pi, L_n)`$. In particular $`m(P_n) \in L_{n+1} \setminus L_n`$, so
```math
L_1 \subsetneq L_2 \subsetneq L_3 \subsetneq \cdots,
```
which is **Boyd's strict hierarchy conjecture** (D. W. Boyd, 1981), stated in Google DeepMind's *Formal Conjectures* as [`MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean).

The proof is formalized in Lean 4 on top of OpenAI's formalization of arithmetic tensor geometry ([`openai/math`](https://github.com/openai/math), Apache 2.0). Everything is machine-checked: `lake build Boyd` succeeds with no `sorry` and no new axioms, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for all four theorems below, and `leanchecker` replays every declaration of all 29 `Boyd` modules through the kernel.

**Paper:** [paper/boyd-strict-hierarchy-atg.pdf](paper/boyd-strict-hierarchy-atg.pdf). The earlier paper proof is in [PROOF.md](PROOF.md) (Revision 2.1); the Lean proof takes a different route for its Sections 2–4 (see below).

## Lean theorems

| Lean name | Statement |
| :--- | :--- |
| `Boyd.boyd_mahler_measure_strict_hierarchy_conjecture` | `1 ≤ n → intLogMahlerSet n ⊂ intLogMahlerSet (n + 1)` (the Formal Conjectures statement) |
| `Boyd.transcendence_witness` | `m(P_n)` is transcendental over the field generated over `qbar` by `π` and `intLogMahlerSet n` |
| `Boyd.boyd_strict_hierarchy_one` | `intLogMahlerSet 1 ⊂ intLogMahlerSet 2` (needs less of `openai/math`) |
| `Boyd.transcendence_P1_over_F1` | `m(P_1) = 2G/π` is transcendental over the field `F1` of one-motive periods |

The definitions `torusPoint`, `logMahlerMeasure` and `intLogMahlerSet` are copied verbatim from Formal Conjectures ([`lean/Boyd/MahlerDefs.lean`](lean/Boyd/MahlerDefs.lean), [`lean/Boyd/Statement.lean`](lean/Boyd/Statement.lean)).

## How the proof works

1. **The witness** ([`SechLaw`](lean/Boyd/SechLaw.lean), [`SechFourier`](lean/Boyd/SechFourier.lean), [`SumLaw`](lean/Boyd/SumLaw.lean), [`SechConv`](lean/Boyd/SechConv.lean), [`WitnessPn`](lean/Boyd/WitnessPn.lean), [`WitnessDecomp`](lean/Boyd/WitnessDecomp.lean)). Jensen's formula gives $`m(P_n) = \mathbb{E}[\max(0, X_1 + \dots + X_n)]`$ for independent $`X_j`$ with density $`1/(\pi \cosh x)`$. Their characteristic function is $`\mathrm{sech}(\pi t/2)`$ (from Euler's Beta integral), which gives the recursion $`\mu_{n+2} = \frac{n^2 + 4x^2/\pi^2}{n(n+1)}\,\mu_n`$ for the laws of the sums. From the base cases $`n = 1, 2`$, $`m(P_n)`$ is a combination of $`L(\chi_{-4}, 2j+2)`$ ($`n`$ odd) or $`\zeta(2j+3)`$ ($`n`$ even) with coefficients in $`\mathbb{Q}(\pi)`$, and the coefficient of the value of weight $`n + 1`$ is nonzero.
2. **Mahler measures are Kontsevich–Zagier periods of bounded dimension** ([`MahlerSplit`](lean/Boyd/MahlerSplit.lean), [`Cayley`](lean/Boyd/Cayley.lean), [`RootIntegral`](lean/Boyd/RootIntegral.lean), [`Vieta`](lean/Boyd/Vieta.lean), [`RootSetSA`](lean/Boyd/RootSetSA.lean), [`RootSlices`](lean/Boyd/RootSlices.lean), [`RootChain`](lean/Boyd/RootChain.lean), [`MahlerKZ`](lean/Boyd/MahlerKZ.lean)). Jensen's formula in one variable, the Cayley substitution $`s = \tan(\pi(\theta - \frac{1}{2}))`$ and $`2\log^+|\alpha| = \int_1^\infty \mathbf{1}[t < |\alpha|^2]\,dt/t`$ write every element of $`L_N`$ through $`\pi`$ and integrals of $`1/(t \prod_j (1 + s_j^2))`$ over sets "at least $`k`$ roots with $`|\alpha|^2 > t`$". By Viète's formulas these sets are first-order definable; `openai/math`'s semialgebraic calculus (`sadef`) and quantifier elimination make them Kontsevich–Zagier domains in $`N`$ variables.
3. **Weights** ([`KZWeight`](lean/Boyd/KZWeight.lean)). By `openai/math`'s `KZ.CellCapture`, a Kontsevich–Zagier integral in $`d`$ variables is a combination of periods of cells of smooth affine varieties of dimension $`\le d`$; their Hodge filtration is in $`[0, d]`$, so their weights are in $`[0, 2d]`$. Hence $`L_n`$ lies in the field `boundedWeightField (2 * n)` of periods of geometric systems of weight span $`\le 2n`$. This replaces Theorem 2.1 of `PROOF.md`.
4. **Weight-gap separation** ([`WeightGap`](lean/Boyd/WeightGap.lean), adapted from `openai/math`). OpenAI's derivations for Dirichlet values of weight $`k`$ kill the periods of every geometric system of weight span $`< 2k`$ (`RSys.VelocityPart.zero_low`). For $`k = n + 1`$ such a derivation kills $`\pi`$ and $`L_n`$ but not $`m(P_n)`$ ([`StageTwo`](lean/Boyd/StageTwo.lean)).

The results of `openai/math` used (all as proved theorems `….assembled`): `DirichletOverOne`, `OneKummerTheory`, `GeometricGeneric`, `HComparisonTheorem`, `ShortF1`, `PathConjugates`, `FreeLine`, `FrameMixed`, `Geo.LogComparison`, `KZ.CellCapture`, `Geo.SA.QE`, and the theorems they depend on. Only the modules these need are vendored and built (2,941 of the 3,666 modules imported by `Proofs.CommonPeriodFields`); the `assembled` theorems are copied verbatim into [`lean/Boyd/OAIInputs.lean`](lean/Boyd/OAIInputs.lean) and [`lean/Boyd/OAIInputsKZ.lean`](lean/Boyd/OAIInputsKZ.lean).

## Verification

Checked on 27–28 December 2026 with Lean `v4.34.1` on Linux (Ubuntu 24.04, x86_64), from a clean build (Mathlib from its cache, all of `openai/math` and `Boyd` compiled):

| Check | Result |
| :--- | :--- |
| `lake build Boyd` | `Build completed successfully (8243 jobs)` — 2,941 `openai/math` modules and 29 `Boyd` modules |
| `#print axioms` ([`verif/Axioms.lean`](verif/Axioms.lean)) | `[propext, Classical.choice, Quot.sound]` for `boyd_mahler_measure_strict_hierarchy_conjecture`, `transcendence_witness`, `boyd_strict_hierarchy_one`, `transcendence_P1_over_F1` |
| `leanchecker` ([`verif/run_leanchecker.sh`](verif/run_leanchecker.sh)) | all 29 `Boyd` modules: ok |
| Source scan | no `sorry`, `admit`, `native_decide` or `axiom` in `lean/Boyd` (29 files) or `lean/OAI` (3,693 files) |

Details: [verif/RESULTS.md](verif/RESULTS.md).

## Building

```
cd lean
lake build Boyd
```

Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2` (vendored under `lean/OAI/`, byte-identical to that commit). **Memory.** A few `openai/math` modules need far more memory than a desktop has. Peak resident memory of single `lean` processes: `Deep.Absolute.PPOmegaAction` about 174 GB (3 h 13 min on one core of a Xeon Platinum 8273CL), `Deep.Absolute.PPProjective` about 120 GB (67 min), `Geo.Katz.Fiber` about 56 GB; most other modules need 1–3 GB. The reference build ran on a rented 28-core machine with 762 GB of RAM (about 4.5 hours in total); it cannot finish on a 16 GB machine.

## Relation to `PROOF.md`

- Section 1 (closed forms of $`m(P_n)`$): the Lean proof uses the structural decomposition above, not the explicit coefficients $`\alpha_{n,j}`$; the table of small cases and the numerical checks of Section 5 are not formalized.
- Section 2 (a cohomology system $`M_Q`$ of Frobenius weights in $`[0, 2n]`$, via Hironaka resolution, pole elimination, an étale cover and affine suspension): replaced by steps 2–3 above.
- Sections 3–4 (2-adic monodromy of the polylogarithm extension, Frobenius weight gap, Period Orbit Bound): replaced by OpenAI's archimedean derivations (step 4).

## Dependencies & attribution

- **Arithmetic tensor geometry:** OpenAI, [`openai/math`](https://github.com/openai/math) (Apache 2.0), December 2026; the vendored files keep their license ([`lean/OAI_LICENSE`](lean/OAI_LICENSE)).
- **Statement:** Google DeepMind, [*Formal Conjectures*](https://github.com/google-deepmind/formal-conjectures) (Apache 2.0).
- **Classical literature:** D. W. Boyd (*Canad. Math. Bull.* 24, 1981, 453–469), M. N. Lalín (*J. Number Theory* 116, 2006, 102–139), C. J. Smyth (1981), W. M. Lawton (1983), M. Kontsevich & D. Zagier (*Periods*, 2001).
- **AI assistance:** Discovered and independently audited with AI assistance (Gemini 4 Neon, GPT-6.3 Astra). Lean 4 formalization and paper with Claude Opus 5.6 and Claude Opus 5.5 (Anthropic).

## License

Apache License 2.0 — see [LICENSE](LICENSE).
