# Sidon selections of pairs with prescribed sums

lfalive · [First posted 19 December 2026](https://github.com/lfalive/math-papers/blob/3131acd53280de642f76a65be00b727701c599fa/paper/sidon-pairs/paper.pdf) · Revised 20 December 2026 (v2) · Research preprint

[Paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Given distinct integers $t_1,\ldots,t_k$, choose $x_i$ from the prescribed list $A_i$ and take the pair $(x_i,t_i-x_i)$. All $2k$ endpoints must be distinct, and their unordered two-term sums must all be different. This includes doubles and sums between columns. For example, $(1,10)$ and $(3,12)$ fail because $1+12=3+10$.

## Arbitrary targets

For sufficiently large $k$, Theorem 5 gives a selection for any family of at most $k$ rows with distinct targets if every list has at least

$$
m_0=\left\lceil C k^{17/6}(\log k)^2\right\rceil
$$

entries. There is no diameter, energy or difference condition. Lists of length at least $m'\ge m_0$ give at least $m'-m_0+1$ selections by deleting the used entry from each row after every round. Neither $C$ nor the starting point is explicit.

An affine projection assigns two labels per row, using a parabola and a constant cyclic factor from the [Haight–Ruzsa method](https://arxiv.org/pdf/1601.04146v1#page=3). Conditioning on a single row's centre accounts for the dependence between its target and its list. A second moment bounds the number of rows that cannot use the assigned labels. We choose entries for these exceptional rows first, keeping the sum of conflict probabilities small at every remaining row.

**Extending a selection.** Suppose $b$ rows already have fixed pairs. Their endpoints must be jointly Sidon and no two of them, even the same one twice, may sum to any remaining target. Theorem 6 extends these pairs if each free list has at least

$$
\left\lceil C\big(k^{17/6}+k^{5/2}\sqrt b\big)(\log k)^2\right\rceil
$$

entries. For $b\le k^{2/3}$ this has the same order as $m_0$. Two random translations control conflicts involving fixed endpoints. Theorems 5 and 6 concern one finite family.

## Choices on all cliques of a graph

The next bounds concern a different range of instances and use $b$ for the multiplicity of a nonzero difference.

Fix $0<\varepsilon<1$. For all sufficiently large $k$, either condition below gives at least $\lceil(1-\varepsilon)m\rceil$ selections from lists of size $m$. In each row the selected entries are distinct across the selections. Each selection must satisfy the Sidon condition on its own. Lists may overlap and two orientations of a pair count as different entries if both occur.

| Lists | Sufficient size |
| --- | --- |
| Arbitrary | $C_\varepsilon k^3/\log k$ |
| Each nonzero difference occurs at most $b$ times within a list | $C_\varepsilon\sqrt{b k^3/\log k}$ |

The constant is independent of $b\ge1$. Weak Sidon lists, where sums of distinct elements determine the unordered pair, allow $b=2$. If list sizes vary, take $m$ to be the shortest length and truncate the others.

The theorem works on any nonempty finite or countably infinite graph of rows with at most $k$ vertices in each closed neighbourhood. Adjacent targets must be distinct. In each selection the endpoints on every clique must be Sidon. This includes all overlapping intervals of $H$ consecutive rows with $k=2H-1$. The constants and starting point depend on an external matching theorem. No explicit small-size guarantee follows.

## Two bounds on repetitions

Write $r_A(d)$ for the number of ordered pairs in $A^2$ with difference $d$. For fixed $0<\delta\le1/4$ and $1\le m\le k^3$, Theorem 1 gives the same conclusion if each list satisfies

$$
\sum_d r_A(d)^2\le c\,m^4\log k/k^3,\qquad
\sum_{\substack{s,t\in U\\s\ne t}}r_A(s-t)\le m^3/k^{2+\delta}\quad (U\subset\mathbb Z,\ |U|\le k).
$$

Here $c>0$ depends only on $\varepsilon,\delta$. The second bound controls concentrations that the total energy can miss. We forbid partial sums that allow too many four-row completions. A Cauchy–Schwarz estimate counts the diagonal only on contributing pairs and bounds the cost of these exclusions. [Theorem 1.16 of Delcourt and Postle](https://arxiv.org/pdf/2204.08981v4#page=7) then gives disjoint selections. The star construction for independent transversals also appears in [Dai and Gan, Lemma 3.2](https://arxiv.org/pdf/2610.28468#page=7).

For each fixed $\eta>0$ the first bound implies the second when $m\ge k^{2+\eta}$ and $0<\delta<\min(\eta,1/4)$. At $k=4n$, for every $1\le m\le k^2/16$, Proposition 4 gives a common list with energy at most $6m^2+128m^4/k^3$ that admits no valid selection for suitable targets. The exponent 2 concerns the sufficiency of the energy bound. There remains a gap between the quadratic lower bound and Theorem 5 for arbitrary lists.

## Verification

From the repository root with the pinned Lean toolchain and Mathlib cache, run

~~~sh
lake build SidonCrowds SidonAxes SidonArc SidonBudget SidonOffsets
lake env lean paper/sidon-pairs/checks/Check.lean
lake env lean paper/sidon-pairs/checks/CheckAssigned.lean
python paper/sidon-pairs/checks/exact.py
python paper/sidon-pairs/checks/assigned.py
~~~

- [SidonCrowds.lean](lean/SidonCrowds.lean) proves the finite incidence estimate of Lemma 3, the number and cost of frequent partial sums, a degree trimming bound and the energy and off-diagonal bounds for bounded differences. The theorem `blocked` proves the pigeonhole implication for Proposition 4 under the assumption that mixed sums within a common class are targets.
- [Check.lean](checks/Check.lean) gives a single exclusion set with a uniform cost bound for bounded differences and reports the axioms of nine declarations.
- [exact.py](checks/exact.py) uses Python 3.10 or newer and the standard library. It checks 32,768 incidence instances, 253,357 collision tests, four-row windows with repeated targets outside each window and 66,064 subsets of three small examples. These are finite consistency checks.
- The graph reduction, the asymptotic arguments, the matching theorem and the construction and sampling estimates in Proposition 4 are paper proofs or cited results.
- [SidonAxes.lean](lean/SidonAxes.lean) verifies the parabola identities and recovery under the axis and separation hypotheses. [SidonOffsets.lean](lean/SidonOffsets.lean) verifies the translation identities in Section 15.
- [SidonArc.lean](lean/SidonArc.lean) bounds the height sums and second moment given the layer counts and joint probability bounds. [SidonBudget.lean](lean/SidonBudget.lean) verifies the choice by a potential and the numerical local lemma under their stated hypotheses.
- [CheckAssigned.lean](checks/CheckAssigned.lean) lists the axiom dependencies of 26 declarations. [assigned.py](checks/assigned.py) tests finite instances of label and translation recovery, the cyclic construction, arc measures, the axis count and the avoidance inequality.
- The cyclic construction, the projection probabilities, the bounds on conflicts and the asymptotic estimates in Theorems 5 and 6 have paper proofs. Neither theorem depends on the matching result for graphs.

OpenAI Codex assisted with the mathematics, writing, formalization and checks. This preprint has not been peer reviewed.
