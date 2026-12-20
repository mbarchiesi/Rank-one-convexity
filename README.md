# Rank-one convexity: Lean formalizations

Lean 4 / Mathlib formalizations of papers on rank-one convexity. Each paper has
its own folder, with the paper (PDF and TeX source), a report on what the Lean
development verifies and a self-contained Lake package.

| Folder | Paper | What Lean proves | Lean package |
|---|---|---|---|
| [`Isotropic/`](Isotropic) | M. Barchiesi and C. Mantegazza, *Quasiconvexity and polyconvexity of homogeneous isotropic integrands in the plane*, preprint (2026), [cvgmt](https://cvgmt.sns.it/paper/8377/) | Theorems 1.1 and 1.2; one direction of Theorem 1.1 assumes the inequality of Agazzi et al. for the disk integrand | [`Isotropic/lean`](Isotropic/lean), library `Paper1` |

The formalization of a second paper will be added in a folder of its own.

The papers are also on the CVGMT preprint server. The README of each folder
says what is formalized, which hypotheses are assumed,
how to check the formalization and how AI was used.

## Checking the formalizations

Each Lake package builds on its own. Install
[elan](https://github.com/leanprover/elan), clone this repository and run, for
example,

```sh
cd Isotropic/lean
lake exe cache get        # precompiled Mathlib
lake build
```

The workflow in `.github/workflows/ci.yml` does this for every package. It also
scans the sources for `sorry`, axioms and other escape hatches, checks the
axioms behind the main theorem, compares the stored Lean probes with their
output and replays the compiled modules with the toolchain's `leanchecker`.

## License and citation

The code is released under the Apache License 2.0; see [`LICENSE`](LICENSE)
and [`NOTICE`](NOTICE). To cite a formalization, cite the corresponding paper;
the README of each folder gives the reference, and [`CITATION.cff`](CITATION.cff)
gives the current one.
