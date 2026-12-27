# Verification results

Checked on 27–28 December 2026.

## Environment

- Rented Linux machine (vast.ai): Intel Xeon Platinum 8273CL, 28 cores, 762 GB of RAM, Ubuntu 24.04.5 LTS, x86_64.
- `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`, `Lake version 5.0.0-src+5045d00`.
- Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` from its cache (`lake exe cache get`); `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`, vendored under `lean/OAI/` (3,693 files, byte-identical to that commit).
- The checked sources are byte-identical to this repository (SHA-256 of every file in `lean/Boyd/`, `verif/Axioms.lean`, `lean/lake-manifest.json`, `lean/lean-toolchain`). The only difference on the build machine: `lean/lakefile.toml` had the extra line `weakLeanArgs = ["-j4"]` (threads per `lean` process; weak arguments are not part of Lake's build trace).

## Build

From a clean `.lake` (only Mathlib from its cache):

```
lake build <the nine largest openai/math modules>   # Build completed successfully (5182 jobs), 213 min
lake build Boyd                                     # Build completed successfully (8243 jobs), 62 min
```

2,941 `openai/math` modules and the 29 `Boyd` modules; no errors and no warnings in `Boyd`.

Modules that took longest (wall time of one `lean` process) and their approximate peak resident memory:

| Module | Time | Peak memory |
| :--- | ---: | ---: |
| `Deep.Absolute.PPOmegaAction` | 3 h 13 min | ≈ 174 GB |
| `Deep.Absolute.PPProjective` | 67 min | ≈ 120 GB |
| `Geo.Deligne.MixedLog` | 44 min | |
| `Deep.Relative.Reflect` | 38 min | |
| `Deep.Frob.RelayEval` | 31 min | |
| `Geo.Katz.Fiber` | 29 min | ≈ 56 GB |
| `Deep.Absolute.UnitComparison` | 24 min | |

(All under `OAI.NumberTheory.Transcendence`.) These modules cannot be built on a 16 GB machine.

## `#print axioms` ([`Axioms.lean`](Axioms.lean))

```
'Boyd.boyd_mahler_measure_strict_hierarchy_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Boyd.transcendence_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Boyd.boyd_strict_hierarchy_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Boyd.transcendence_P1_over_F1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `leanchecker` ([`run_leanchecker.sh`](run_leanchecker.sh))

`lake env leanchecker <module>` for each of the 29 `Boyd` modules: all **ok**. Per-module output: [`leanchecker.txt`](leanchecker.txt). After a final lint fix in `StageTwoMain.lean` (`have` instead of `haveI` inside a tactic proof), that module was rebuilt and checked again: `Boyd.StageTwoMain | ok | 15 s`, and `#print axioms` gave the same output.

## Source scan

No `sorry`, `admit`, `native_decide` or `axiom` declaration in `lean/Boyd/` (29 files) or in `lean/OAI/` (3,693 files); the word "admit" occurs only in English comments.
