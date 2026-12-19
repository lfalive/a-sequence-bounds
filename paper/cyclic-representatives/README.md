# Freiman maps from subsets of integers onto cyclic groups

lfalive · 19 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

How many distinct integers suffice to select one representative $x_i$ for each residue modulo $k$, with every equality $x_i+x_j=x_u+x_v$ forcing $i+j\equiv u+v\pmod{k}$?

Let $F(k)$ be the smallest number that always suffices. We prove

$$
k(\log k-4\log\log k-O(1))\ \le\ F(k)\ \le\ 2k(\log_2 k)^{\log_2 3}.
$$

The lower bound is asymptotic, with natural logarithm. The upper bound holds for $k\ge2$. For $k=31$, any **619 distinct integers** suffice.

A random affine map places the points in rows of residue classes. Every row can miss some labels. Rows whose ternary digits are all 0 or 1 can be translated together so that no label remains missing. At each step, a single shift works simultaneously for many pairs of rows. Equal sums of row indices force equal sums of each pair of digits, so the shifts cancel.

The number of rows doubles at every step. Choosing the largest power of two at most $\log_2 k$ and using $2^x-1\le x^{\log_2 3}$ for $1\le x\le2$ gives the stated constant.

The appendix gives a sharper finite argument for $k=31$. Two overlapping translates of an interval detect when a lone hit lies near one end. Iterating the resulting bound gives a projection with at most 124 empty cells out of 279. We choose four of the nine rows in a square with at most 54 vacancies, then choose which axis to translate first. The two translations together fill every label.

For the lower bound we study the graph $D$ of a labelling on $k$ points in an interval of length $N$. If the labels preserve equal pair sums, $D+D$ has at most $2N$ points. A probability vector minimizing a quadratic form gives a weighted count of representations in $D+D-D$. At each labelled point, this count separates the correct label from every other one. Sampling its Fourier coefficients gives a family of at most $\exp(O((N/k)\log^2 N))$ functions on the interval that contains an extension of every such labelling. A random subset of the interval can then miss a label under every function in that family.

## Verification

- [CyclicRepresentatives.lean](lean/CyclicRepresentatives.lean) proves the finite template criterion and the row doubling argument. It imports the finite-field lemmas from [Sidon subsets of arbitrary sets](../sidon-subsets/).
- [CyclicFour.lean](lean/CyclicFour.lean) proves the overlapping interval bound, the choice of four rows and the estimate $F(31)\le 619$.
- [Check.lean](checks/Check.lean) states both finite bounds for arbitrary integer sets as the existence of a bijection onto the cyclic group. The axiom checks use only propositional extensionality, classical choice and quotient soundness.
- [exact.py](checks/exact.py) reproduces the table by integer binary search and checks the appendix by exact rational arithmetic. It also checks the weighted counts and Fourier normalizations on all 2,096 consistent labellings for $N=7$ and $k=4$.
- The lower bound, the passage to logarithms, the four-row variant for other orders and the torsion-free extension have paper proofs.

From the repository root, with the pinned Mathlib cache available, run

```sh
lake build CyclicFour
lake env lean paper/cyclic-representatives/checks/Check.lean
python paper/cyclic-representatives/checks/exact.py
tectonic paper/cyclic-representatives/paper.tex
```

This preprint has not been peer reviewed. OpenAI Codex assisted with the mathematics, formalization, tests and writing. No claim of historical priority is made.
