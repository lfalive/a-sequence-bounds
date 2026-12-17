# Mathematical papers and Lean proofs

Research notes and preprints by **lfalive**. Each entry links the manuscript, its editable source and the corresponding verification material. The papers have not been peer reviewed.

## Papers

### 02 · [A thin partition of the primes for simultaneous Goldbach representations](paper/thin-primes/)

17 December 2026 · Additive number theory

A single labelling of the primes works across overlapping intervals. We give matching order bounds for the number of disjoint classes when logarithmically many strict representations are required. The paper derives an almost-all result with one shared exceptional set. The Lean library proves the transfer and counting theorems. The analytic argument is in the manuscript.

[PDF](paper/thin-primes/thin-primes.pdf) · [LaTeX](paper/thin-primes/thin-primes.tex) · [Lean](ThinPrimes.lean) · [中文说明](docs/thin-primes.zh.md) · [Citation](paper/thin-primes/CITATION.cff)

### 01 · [An A-sequence with reciprocal sum exceeding 2.0661062616](paper/)

17 December 2026 · Additive combinatorics

A 428-term prefix answers S. C. Yang's question about the threshold 2.0660. A longer construction with an infinite geometric tail yields a stronger lower bound for [Erdős problem 876](https://www.erdosproblems.com/876). The exact supremum remains open in this work.

[PDF](paper/note.pdf) · [LaTeX](paper/note.tex) · [Lean](ReciprocalBest.lean) · [中文说明](docs/zh.md) · [Citation](paper/CITATION.cff)

## Reproduce the formal proofs

Install [elan](https://github.com/leanprover/elan) and run these commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean scripts/Check.lean
lake env lean scripts/CheckThin.lean
```

[Lean 4.36.0](lean-toolchain) and the [Mathlib revision](lake-manifest.json) are pinned. The two papers share dependencies and build independently. Each check file restates a result from a reader's perspective. The expected axiom dependencies of the main declarations are `propext`, `Classical.choice` and `Quot.sound`.

To rebuild either PDF, run `tectonic paper/note.tex` or `tectonic paper/thin-primes/thin-primes.tex`. The [first paper](paper/) also includes independent Python checks.

## Citation and scope

Use the citation file accompanying the individual paper. For a reproducible reference, include the Git commit and theorem name. The original A-sequence PDF and source retain their paths. OpenAI Codex assisted with the mathematics, formalization, checks and writing. Historical priority is not claimed.

## 中文索引

- [素数的固定稀疏分组与同时哥德巴赫表示](docs/thin-primes.zh.md) · 分组和计数已形式化，解析估计见正文。
- [一个倒数和超过 2.0661062616 的 A 序列](docs/zh.md) · 包含两种构造、原题出处和复算办法。
