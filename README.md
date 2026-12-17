# Mathematical papers and Lean proofs

Preprints and verification material by **lfalive**. Each paper has its own directory. The papers have not been peer reviewed.

| Paper | Read | Verify |
| --- | --- | --- |
| [An A-sequence with reciprocal sum exceeding 2.0661062616](paper/a-sequence/) | [PDF](paper/a-sequence/paper.pdf) · [中文](paper/a-sequence/README.zh.md) | [Lean](paper/a-sequence/lean/) · [Checks](paper/a-sequence/checks/) |
| [A thin partition of the primes for simultaneous Goldbach representations](paper/thin-primes/) | [PDF](paper/thin-primes/paper.pdf) · [中文](paper/thin-primes/README.zh.md) | [Lean](paper/thin-primes/lean/) · [Checks](paper/thin-primes/checks/) |
| [A fixed Sidon set of small prime summands](paper/sidon-banks/) | [PDF](paper/sidon-banks/paper.pdf) · [中文](paper/sidon-banks/README.zh.md) | [Lean](paper/sidon-banks/lean/) · [Checks](paper/sidon-banks/checks/) |

## Results and scope

- **A-sequence** · A construction with an infinite tail gives the stated lower bound. A 326-term witness exceeds S. C. Yang’s threshold of 2.0660. The [literature notes](paper/a-sequence/checks/literature.md) and exact calculations document the comparison.
- **Thin partitions** · One labelling of the primes works across overlapping intervals. Lean proves the transfer and counting theorems. The paper supplies the analytic argument for the almost-all application.
- **Small summands** · A single Sidon set controls both the height and number of representations. Lean proves the transfer from an explicit estimate. The paper derives that estimate under Dirichlet GRH.

## Reproduce the proofs

All three libraries share the pinned [Lean toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json). From the repository root run

```sh
lake exe cache get
lake build
lake env lean paper/a-sequence/checks/Check.lean
lake env lean paper/thin-primes/checks/Check.lean
lake env lean paper/sidon-banks/checks/Check.lean
```

Each directory contains `README.md`, `README.zh.md`, `paper.pdf`, `paper.tex`, `CITATION.cff`, `lean/` and `checks/`. Each reader’s check restates a result independently of the main theorem’s presentation. The A-sequence checks include two Python scripts. Rebuild any PDF with `tectonic paper/<directory>/paper.tex`.

## 中文索引

- [A 序列的倒数和超过 2.0661062616](paper/a-sequence/README.zh.md) · 含高倒数和构造、超过 2.0660 的 326 项短见证和独立复算。
- [固定素数分组与同时哥德巴赫表示](paper/thin-primes/README.zh.md) · 分组、计数已经形式化，解析估计见正文。
- [用固定的 Sidon 素数集寻找小素加数](paper/sidon-banks/README.zh.md) · 选取与例外界已形式化，论文的解析输入以 Dirichlet 广义黎曼猜想为前提。

## Citation and previous versions

Use the citation file in the paper’s directory and include the Git commit for reproducibility. OpenAI Codex assisted with the mathematics, formalization, checks and writing. Historical priority is not claimed.

The manuscripts from before the directory change remain available as permanent links for [the A-sequence paper](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/note.pdf) and [the thin-partition paper](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/thin-primes/thin-primes.pdf).
