# Reciprocal sums of A-sequences

**A Lean 4 proof of a lower bound for the reciprocal-sum question in [Erdős problem 876](https://www.erdosproblems.com/876).**

An A-sequence is an increasing sequence of positive integers in which no term is a sum of distinct earlier terms. Let $R$ denote the supremum of the sums of their reciprocals. The theorem in this repository proves

$$R > 2.0661062616.$$

The witness has a finite part of 16,297 terms and an infinite geometric tail. The theorem proves existence, the subset-sum restriction, convergence and the strict numerical inequality together. It does not determine $R$ or reach the separate research desk target of $2.1$. Priority remains unverified.

[English research note](paper/note.pdf) · [Literature check](docs/literature.md) · [中文构造与证明](docs/zh.md) · [Lean source](ReciprocalBest.lean) · [Independent integer check](scripts/verify.py)

The numerical threshold exceeds the one stated in [Yang's 2009 abstract](http://jmre.ijournals.cn/en/ch/reader/view_abstract.aspx?file_no=20090423&flag=1) by 0.0006697706. The comparison concerns the published inequalities. We have not verified the exact sum of Yang’s example.

## Reproduce the proof

Install Lean via [elan](https://github.com/leanprover/elan). Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 ReciprocalBest.lean
python scripts/verify.py
```

Lean 4.36.0 and the exact Mathlib revision are fixed by the toolchain and Lake manifest. The Python program requires Python 3.10 or newer and the standard library. Leave assertions enabled. Lean does not call the Python program or trust its output.

The final command in the Lean file prints the dependencies of `ReciprocalBlocks.erdos_partial`. The expected list is `[propext, Classical.choice, Quot.sound]`. The proof uses kernel reduction for its finite certificates.

| What to inspect | Declarations in the Lean file |
| --- | --- |
| Adding blocks without introducing forbidden sums | `add_rows`, `lift_gaps` |
| The explicit prefix and its admissibility | `first`, `second`, `third`, `freeC` |
| Integer lower certificate | `certA`, `certB`, `certC`, `cert`, `real_bound` |
| Infinite completion and final statement | `extend`, `constructive_lower`, `erdos_partial` |

The Python cross-check directly enumerates reachable sums up to the largest of the first 473 terms, checks the 682 distinct positive offset differences used in the final block, and bounds the entire reciprocal sum by outward rounding. It gives

$$2.06610626730174687757275688206374 \le s < 2.06610626730174687757275688222672.$$

This sharper numerical interval is a cross-check for this witness. The formal theorem claims the earlier strict lower bound.

## Provenance

This is a private research draft maintained by lfalive. The construction, code and exposition were developed with OpenAI Codex. The machine-checked claim concerns the construction. It carries no claim of peer review, priority or an optimal constant. The reference point is the reciprocal-sum question, independent of the gap-growth question on the same problem page.
