# Sidon selections of pairs with prescribed sums

lfalive · 19 December 2026 · Research preprint

[Paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Given distinct integers $t_1,\ldots,t_k$, choose $x_i$ from the prescribed list $A_i$ and take the pair $(x_i,t_i-x_i)$. All $2k$ endpoints must be distinct, and their unordered two-term sums must all be different. This includes doubles and sums between columns. For example, $(1,10)$ and $(3,12)$ fail because $1+12=3+10$.

## How many choices suffice?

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

For each fixed $\eta>0$ the first bound implies the second when $m\ge k^{2+\eta}$ and $0<\delta<\min(\eta,1/4)$. At $k=4n$, for every $1\le m\le k^2/16$, Proposition 4 gives a common list with energy at most $6m^2+128m^4/k^3$ that admits no valid selection for suitable targets. The exponent 2 concerns the sufficiency of the energy bound. For arbitrary lists the quadratic lower bound and the cubic upper bound divided by $\log k$ still differ.

## Verification

From the repository root with the pinned Lean toolchain and Mathlib cache, run

~~~sh
lake build SidonCrowds
lake env lean paper/sidon-pairs/checks/Check.lean
python paper/sidon-pairs/checks/exact.py
~~~

- [SidonCrowds.lean](lean/SidonCrowds.lean) proves the finite incidence estimate of Lemma 3, the number and cost of frequent partial sums, a degree trimming bound and the energy and off-diagonal bounds for bounded differences. The theorem `blocked` proves the pigeonhole implication for Proposition 4 under the assumption that mixed sums within a common class are targets.
- [Check.lean](checks/Check.lean) gives a single exclusion set with a uniform cost bound for bounded differences and reports the axioms of nine declarations.
- [exact.py](checks/exact.py) uses Python 3.10 or newer and the standard library. It checks 32,768 incidence instances, 253,357 collision tests, four-row windows with repeated targets outside each window and 66,064 subsets of three small examples. These are finite consistency checks.
- The graph reduction, the asymptotic arguments, the matching theorem and the construction and sampling estimates in Proposition 4 are paper proofs or cited results.

OpenAI Codex assisted with the mathematics, writing, formalization and checks. This preprint has not been peer reviewed.
