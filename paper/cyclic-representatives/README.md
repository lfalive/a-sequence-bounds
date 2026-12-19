# Freiman maps from subsets of integers onto cyclic groups

lfalive · 19 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

How many distinct integers suffice to select one representative $x_i$ for each residue modulo $k$, with every equality $x_i+x_j=x_u+x_v$ forcing $i+j\equiv u+v\pmod{k}$?

Let $F(k)$ be the smallest number that always suffices. We prove

$$
(2/3-o(1))k\log k\ \le\ F(k)\ \le\ 24k(\log_5 k)^{\log_2 3}.
$$

The lower bound is asymptotic, with natural logarithm. The upper bound holds for $k\ge5$. For example, any 747 distinct integers suffice for $k=31$.

A random affine map places the points in rows of residue classes. Every row can miss some labels. Rows whose ternary digits are all 0 or 1 can be translated together so that no label remains missing. At each step, a single shift works simultaneously for many pairs of rows. Equal sums of row indices force equal sums of each pair of digits, so the shifts cancel.

For the lower bound, any $k$-element subset $W$ of an interval of length $N$ with $k\ge N^{2/3}$ admits a small set $S\subseteq W$ satisfying $W\subseteq S+S-S$. This limits the number of possible assignments of labels on the interval. A random subset can then miss a label under every assignment in the family.

## Verification

- [CyclicRepresentatives.lean](lean/CyclicRepresentatives.lean) proves the finite criterion, the row doubling argument and the bound for $k=31$. It imports the finite-field lemmas from [Sidon subsets of arbitrary sets](../sidon-subsets/).
- [Check.lean](checks/Check.lean) states the binary-row bound for arbitrary integer sets as the existence of a bijection onto the cyclic group. The axiom checks use only propositional extensionality, classical choice and quotient soundness.
- [exact.py](checks/exact.py) evaluates the finite criterion by integer binary search.
- The lower bound, the passage to logarithms and the torsion-free extension have paper proofs.

From the repository root, with the pinned Mathlib cache available, run

```sh
lake build CyclicRepresentatives
lake env lean paper/cyclic-representatives/checks/Check.lean
python paper/cyclic-representatives/checks/exact.py
tectonic paper/cyclic-representatives/paper.tex
```

This preprint has not been peer reviewed. OpenAI Codex assisted with the mathematics, formalization, tests and writing. No claim of historical priority is made.
