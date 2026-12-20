# Quasiconvexity and polyconvexity of homogeneous isotropic integrands in the plane: Lean formalization of Theorems 1.1 and 1.2

Lean 4 / Mathlib formalization of Theorems 1.1 and 1.2 of the paper

> M. Barchiesi and C. Mantegazza, *Quasiconvexity and polyconvexity of
> homogeneous isotropic integrands in the plane*, preprint (2026),
> [https://cvgmt.sns.it/paper/8377/](https://cvgmt.sns.it/paper/8377/).

**One implication is conditional.** Lean proves that rank-one convexity implies
quasiconvexity, one direction of Theorem 1.1, from the inequality of Agazzi et
al. for the disk integrand
([arXiv:2609.28311v2, Theorem 1](https://arxiv.org/pdf/2609.28311v2#page=1)),
which the paper proves in Appendix A. That inequality is not proved in Lean: it
is the hypothesis `DiskQC`. The other direction of Theorem 1.1 and all of
Theorem 1.2 are proved without it.

This folder contains the paper (the PDF posted on the preprint page, version
of 18 December 2026, and its TeX source), a report on what the Lean development
verifies, and the Lean package:

| Paper | Report on the formalization | Lean package | Statements to read |
|---|---|---|---|
| [PDF](Isotropic_rank-one.pdf), [TeX](Isotropic_rank-one.tex) | [PDF](Isotropic_rank-one_formal_verification.pdf), [TeX](Isotropic_rank-one_formal_verification.tex) | [`lean/`](lean), library `Paper1` | [`Statements.lean`](lean/Paper1/Statements.lean) |

Results, sections and equations are cited with the numbers of this version.

## What is formalized

Let `p > 1` and let `F` be a continuous real-valued function on the real
`2 × 2` matrices with `F(UAV) = F(A)` for all rotations `U, V ∈ SO(2)` and
`F(rA) = rᵖ F(A)` for all `r > 0`. Theorem 1.2 also assumes that `F` is
rank-one convex.

[`Statements.lean`](lean/Paper1/Statements.lean) imports only Mathlib. It
defines rank-one convexity, polyconvexity, quasiconvexity (`MorreyQC`) and the
disk hypothesis, states the seven conclusions and combines them in

```lean
def MainGoal : Prop :=
  Target12 ∧ TargetQCtoROC ∧ (DiskQC → TargetROCtoQC)
```

[`Main.lean`](lean/Paper1/Main.lean) proves
`theorem Paper1.main_goal : Paper1.MainGoal`.

| In the paper | Conclusion | Name in `Statements.lean` | Uses `DiskQC` |
|---|---|---|---|
| Theorem 1.1 | quasiconvexity implies rank-one convexity | `TargetQCtoROC` | no |
| Theorem 1.1 | rank-one convexity implies quasiconvexity | `TargetROCtoQC` | yes |
| Theorem 1.2(i) | for `p > 2`, polyconvexity implies `F ≥ 0` | `TargetSuperNec` | no |
| Theorem 1.2(i) | for `p > 2`, `F ≥ 0` implies polyconvexity | `TargetSuperSuff` | no |
| Theorem 1.2(ii) | for `p = 2`, `F` is polyconvex | `TargetQuadratic` | no |
| Theorem 1.2(iii) | for `1 < p < 2`, polyconvexity implies convexity | `TargetSubNec` | no |
| Theorem 1.2(iii) | for `1 < p < 2`, convexity implies polyconvexity | `TargetSubSuff` | no |

`Target12` is the conjunction of the five parts of Theorem 1.2. Quasiconvexity
is tested with smooth maps of period one in both directions, integrated over
the unit square.

### The disk hypothesis

```lean
def disk (A : Mat) : ℝ :=
  if s A + t A ≤ 1 then A.det else 2 * s A - 1

def DiskQC : Prop := MorreyQC disk
```

Here `s(A)` and `t(A)` are the moduli of the conformal and anticonformal parts
of `A`, so that `s + t` is the operator norm and `(s + t)(s − t) = det A`.
`DiskQC` is Theorem 1 of Agazzi et al., stated in the paper as Theorem A.1.
The lemma `disk_difference_iff` in
[`reports/Corollaries.lean`](lean/reports/Corollaries.lean) shows that it is
equivalent to the integral form of that theorem. `DiskQC` is a premise of
`main_goal`, not an axiom, so `#print axioms` does not show it. The
[dependency check](lean/reports/DependencyCheck.txt) records that, among the
final theorems, only `forward` and `main_goal` depend on it. Section VIII of the
report compares the hypothesis with its source; that comparison is a
mathematical judgment outside Lean.

The [README of the Lean package](lean/README.md) gives the conventions, the
routes of the proofs and where they differ from the paper, and the scope of the
formalization. The report covers the same ground in mathematical language.

## Checking the formalization

Install [elan](https://github.com/leanprover/elan), clone this repository and
run

```sh
cd Isotropic/lean
lake exe cache get        # precompiled Mathlib
lake build
lake env lean --stdin <<'LEAN'
import Paper1
#print axioms Paper1.main_goal
LEAN
```

The last command should print
`'Paper1.main_goal' depends on axioms: [propext, Classical.choice, Quot.sound]`.
Mathlib takes several GB of disk space.

To know what has been proved one needs to read `Statements.lean` and the
statement of `main_goal` in `Main.lean`. The Lean kernel checks the proof. The
section [Reproduction](lean/README.md#reproduction) of the package README lists
the further checks: four Lean probes in `lean/reports/`, each stored with its
output, and a replay of the compiled modules with the toolchain's
`leanchecker`. The workflow in `.github/workflows/ci.yml` at the root of the
repository scans the sources for `sorry`, axioms and other escape hatches,
builds the package, checks the axioms behind `main_goal`, compares the output
of each probe with the stored one and runs the replay.

## Toolchain

Lean `v4.37.0-rc1` and Mathlib `v4.37.0-rc1` (commit `31ce06e`), pinned in
`lean/lean-toolchain` and `lean/lake-manifest.json`. Mathlib is the only
dependency. The library has 69 Lean files and 4,827 lines; the four probes in
`lean/reports/` are separate. The sources keep the non-module import format
(`allowNonModules = true` in `lakefile.toml`).

## Folder layout

```text
Isotropic_rank-one.pdf                       the paper
Isotropic_rank-one.tex
Isotropic_rank-one_formal_verification.pdf   report on the formalization
Isotropic_rank-one_formal_verification.tex
lean/                                        Lake package, library Paper1
├── Paper1.lean                              imports the whole library
├── Paper1/
│   ├── Statements.lean                      definitions and the seven statements (imports Mathlib only)
│   ├── Main.lean                            proof of main_goal
│   └── …                                    the steps of the proof
├── reports/                                 four Lean probes with their outputs, leanchecker replay
└── README.md                                guide to the statements and proofs
```

## Use of AI

The Lean formalization was carried out by GPT-6.3 Astra with GPT-6.2 Sol
(OpenAI), as the report states. Marco Barchiesi chose to assume the inequality
of Agazzi et al. and approved the choices made in `Statements.lean`. The
correctness of the deduction is checked by the Lean kernel. The role of AI in
the mathematics is described in the paper itself.

## License and citation

The code is released under the Apache License 2.0; see [`LICENSE`](../LICENSE)
and [`NOTICE`](../NOTICE).

```bibtex
@misc{BarchiesiMantegazza2026Isotropic,
  author = {Barchiesi, Marco and Mantegazza, Carlo},
  title  = {Quasiconvexity and polyconvexity of homogeneous isotropic integrands in the plane},
  year   = {2026},
  note   = {Preprint},
  url    = {https://cvgmt.sns.it/paper/8377/}
}
```
