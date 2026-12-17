# An A-sequence with reciprocal sum exceeding 2.0661062616

**An affirmative answer to S. C. Yang's question on page 755 of [his 2009 paper](http://jmre.ijournals.cn/en/ch/reader/view_abstract.aspx?file_no=20090423&flag=1).** Preprint by lfalive, 18 December 2026.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [中文证明](README.zh.md) · [Lean 4 proof](lean/ReciprocalBest.lean) · [Literature and priority](checks/literature.md)

An A-sequence is a strictly increasing sequence of positive integers in which no term is a sum of distinct earlier terms. Yang asked whether its reciprocal sum can exceed **2.0660**. The answer is yes. We prove two results.

| Witness | Formally verified guarantee | Main Lean declarations |
| --- | --- | --- |
| 16,297 terms followed by an infinite geometric tail | $s>2.0661062616$ | `constructive_lower`, `erdos_partial` |
| 326 terms, extendible to an infinite A-sequence | $s>2.0660$ | `witness326`, `compact_answer` |

This gives a lower bound for the supremum asked for in [Erdős problem 876](https://www.erdosproblems.com/876). The exact supremum, the separate gap-growth question, and the research desk target of 2.1 remain outside these results. Historical priority remains unverified.

## Two choices of row spacing

Start with $1,2,4,8$ and $24i+1$ for $1\le i\le55$. The two constructions share these 59 terms, whose sum is 37,030. Each further row has entries $Di+1081+24j$, starting at row $i=1$ and column $j=0$.

### Higher reciprocal sum

Take $D=52566$ and nine rows of 46 entries. The first entry of row nine is 474,175. It takes the sum from $2.065997961760749\ldots$ at term 427 to $2.066000070686778\ldots$ at term 428. A third family of 43 rows with 368 entries each gives 16,297 terms. The infinite tail starts at 48,799,103,007,297 and doubles each time.

### A 326-term witness above 2.0660

Take $D=46515$ and five full rows of 46 entries, followed by the first 37 entries of row six. The last term is 281,035.

| Terms | Reciprocal sum rounded down to 18 places |
| ---: | ---: |
| 325 | 2.065997149862595081 |
| 326 | 2.066000708138254696 |
| With the doubling tail | 2.066000754771865283 |

Append $42887522\cdot2^j$ for $j\ge0$. Each appended term exceeds the sum of its predecessors by one. The first crossing is specific to this example. We make no claim of minimum length.

The shorter spacing works because the five largest residues in row one sum to 10,565. For nine rows the eight largest sum to 16,616. In each case the old sum plus this residue bound is exactly $D+1081-1$. Reducing either spacing by one makes the first entry of the last row a sum of earlier terms. Section 3 of the [paper](paper.pdf) proves the bound for arbitrary selections of terms.

## Reproduce the proofs

Install Lean with [elan](https://github.com/leanprover/elan). Run from the repository root.

```sh
lake exe cache get
lake build ReciprocalBest
lake env lean paper/a-sequence/checks/Check.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 paper/a-sequence/lean/ReciprocalBest.lean
```

The [toolchain](../../lean-toolchain) pins Lean 4.36.0. The [Lake manifest](../../lake-manifest.json) pins Mathlib and its dependencies. The [external check](checks/Check.lean) imports the built module and restates the infinite-sequence question with the exact threshold $1033/500$. Each of the six `#print axioms` commands should report only `propext`, `Classical.choice` and `Quot.sound`. Lean checks the arithmetic certificates by kernel reduction and uses no output from the Python scripts.

| Proof step | Declarations in `ReciprocalBlocks` |
| --- | --- |
| Adjoining rows and propagating safe offsets | `add_rows`, `lift_gaps` |
| Bounds for the first two families | `budgetA`, `budgetB`, `gapBudgetB`, `freeB` |
| Short witness and first crossing | `runCheck_sound`, `compactFree`, `before_crossing`, `witness326` |
| First crossing of the higher-sum construction | `shortSub`, `shortCard`, `shortCert`, `yang_prefix` |
| Third family and stronger bound | `freeC`, `certA`, `certB`, `certC`, `real_bound` |
| Infinite completion and convergence | `extend`, `compact_answer`, `yang_question`, `erdos_partial` |

## Independent checks

Use Python 3.10 or newer with assertions enabled. Both scripts use only the standard library.

```sh
python paper/a-sequence/checks/compare.py
python paper/a-sequence/checks/verify.py
```

[compare.py](checks/compare.py) reconstructs both examples in Yang's paper from their printed parameters. It checks admissibility by subset-sum enumeration and compares the finite reciprocal sums with exact rational arithmetic. The larger 196-term example in the concluding remark sums to $2.065445162567071\ldots$ in reciprocals.

[verify.py](checks/verify.py) checks all 326 terms of the short witness, both spacing bounds, the first 473 terms of the larger construction, all 682 positive offset differences for the last family, the final residue bound and the integer certificate. Rounding down each finite reciprocal and the whole tail at scale $10^{32}$ encloses our longer example's sum in

$$2.06610626730174687757275688206374 \le s < 2.06610626730174687757275688222672.$$

These extra digits are an independent calculation. The formal bound is the one in the title.

## Rebuild the paper

Run `tectonic paper/a-sequence/paper.tex` from the repository root. The source uses standard LaTeX packages and a self-contained bibliography. The first run may download font and package files. No copy of Yang's paper is required.

## Provenance

Maintained by lfalive. OpenAI Codex assisted with the construction, formalization, computation and writing. This preprint has not been peer reviewed. See [citation metadata](CITATION.cff) for the manuscript details.
