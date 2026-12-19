# A degree multiplicity bound for 2-domination

lfalive · 20 December 2026 · Research preprint

[Paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

For a finite connected simple graph on $n>2$ vertices, let $a$ be the number of vertices of degree at most two. Let $m$ be the largest number of occurrences of any one degree. The minimum size of a set in which every outside vertex has at least two neighbours is denoted by $\gamma_2$.

## Result

Theorem 1 gives the bound

$$
\gamma_2 < a + 0.17541144\,n + 6.46792824\,m.
$$

Order the degrees as $d_1\le\cdots\le d_n$ and put $q=d_{\lceil n/4\rceil}$. If $q\ge17$, then $n\le 4((q-2)m+a)$ and $m\ge2$, so

$$
\gamma_2 + 1 \le m(q+a).
$$

This proves the high-quartile case of [Graffiti.pc Conjecture 389a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/). On orders divisible by four we use the original index $n/4$. On other orders this is the [ceiling variant](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture389a/). No floor variant or conclusion for $q<17$ is asserted by this corollary.

## Why the deletion rule matters

An initial independent sample leaves some vertices with only one selected neighbour. We group their possible repairs into a hypergraph. A transversal can meet several demands with one addition. When processing the original sample in reverse label order, a deletion may create a compulsory repair at one designated neighbour. The score already pays for that repair. Lemma 4 gives a correlation bound even though the score is not monotone. Section 5 converts a choice of one exception into an estimate that can be summed by degree.

## Verification

Use Python 3.10 or later with assertions enabled. For Lean use the repository's pinned toolchain and Mathlib cache. Run from the repository root.

~~~sh
python paper/quartile-domination/checks/bound.py
lake build QuartileDomination
lake env lean paper/quartile-domination/checks/Check.lean
~~~

- [bound.py](checks/bound.py) checks 211 grid points and 83,767 degree cases, including the separate test at the endpoint of the grid. It uses integers and fractions for every acceptance test. A floating logarithm proposes an integer which must pass an independent integer inequality. No parameter table or solver is required.
- [QuartileDomination.lean](lean/QuartileDomination.lean) proves finite weighted covariance, the layer and centre averaging inequalities, the exponential estimate and the integer implication for the quartile bound.
- [Check.lean](checks/Check.lean) combines the averaging inequalities and derives the quartile conclusion given the decimal estimate and the degree counts. It reports the axiom dependencies of seven declarations.
- The graph construction, deletion invariant, probabilistic inputs, transversal lemma and tail estimate have paper proofs. The linear bound for graphs has no complete Lean formalization.

OpenAI Codex assisted with the mathematics, writing and verification. This preprint has not been peer reviewed.
