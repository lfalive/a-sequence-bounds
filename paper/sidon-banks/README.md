# A fixed Sidon set of small prime summands

Research note by lfalive · 17 December 2026 · Preprint

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Lean proof](lean/SidonBanks.lean) · [Citation](CITATION.cff)

Fix a small positive $\varepsilon$. A single set of primes, with at most $O_\varepsilon(\log^2 x)$ elements up to $x$, serves as a list of possible small summands. All unordered pair sums within the list are distinct. A successful representation uses one prime on the list and a second prime outside it.

For example, for even integers up to $X$ one can ask for a small summand at most $n^{3/4}$ and at least $\lfloor (\log_2 X)/8\rfloor$ disjoint pairs. Under Dirichlet GRH, Theorem 1 bounds the number of exceptions by $O_\varepsilon(X^{7/8}(\log X+2)^{3+\varepsilon})$. The same list also works at shorter heights with different exceptional bounds.

## Verification scope

| Part | What is established |
| --- | --- |
| Theorem 1 | The paper assumes Dirichlet GRH and combines Section 6 with Theorem 2. |
| Theorem 2 | [SidonBanks.transfer](lean/SidonBanks.lean) proves the deterministic selection and the two families of tail bounds from the explicit [SupplyEstimate](lean/SidonBanks/Heights.lean). |
| Analytic input | The paper proves estimate (3) under Dirichlet GRH. Section 6 is outside the Lean proof. |

The [reader's check](checks/Check.lean) restates the input and the power bound directly. The proof proceeds from [weighted selection](lean/SidonBanks/Selection.lean) to [the height sequence](lean/SidonBanks/Heights.lean), [cumulative ranks](lean/SidonBanks/Ranks.lean), [contraction](lean/SidonBanks/Drift.lean), [propagation](lean/SidonBanks/Propagation.lean) and [global counts](lean/SidonBanks/Tails.lean).

From the repository root, using the pinned Lean and Mathlib versions, run

```sh
lake build SidonBanks
lake env lean paper/sidon-banks/checks/Check.lean
tectonic paper/sidon-banks/paper.tex
```

OpenAI Codex assisted with research, formalization and writing. The note has not been peer reviewed and makes no historical priority claim.