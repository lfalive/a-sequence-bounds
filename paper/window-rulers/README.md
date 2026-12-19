# Simultaneous Sidon selections on overlapping intervals

lfalive · Research preprint · First posted 19 December 2026 · Revised 20 December 2026 (v3)

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff) · [First version](https://github.com/lfalive/math-papers/blob/bb29b4734b087d3ce7de4f097b85125ea69e6290/paper/window-rulers/paper.pdf) · [Second version](https://github.com/lfalive/math-papers/blob/b5a72d9803a22e847600806811c31473e4577750/paper/window-rulers/paper.pdf)

Choose $x_i$ from a prescribed integer list at each positive integer $i$. On every interval of $k$ consecutive rows, we want **all $2k$ entries** $x_i,2i-x_i$ to form one Sidon sequence. Every sum must identify its unordered pair of positions, even if the two terms come from different columns or a position is used twice. The same choices must work on all overlaps.

## The sharp exponent

For an absolute constant $C$ and all sufficiently large $k$, the following list size suffices.

$$
k^2\exp\!\left(C\sqrt{\log k}\right)
$$

Some lists already require at least $4k^2-O(k^{3/2})$ entries per row on a single interval. This establishes the exponent, leaving the subpolynomial factor open.

The general theorem chooses a common $y_i$ from each list so that, for every $a$ in a fixed finite set of nonzero integers, the entries $a u_i\pm y_i$ are jointly Sidon on each interval. Different multipliers are tested separately. Within each interval the centres must be distinct and have diameter at most $Mk$, with $M$ fixed. The constant in the bound may depend on $M$ and the multiplier set.

* For prescribed sums $t_i$ of either parity satisfying those local conditions, use $u_i=t_i$ and $y_i=2x_i-t_i$, then divide both entries by two.
* For a single interval the diameter condition can be replaced by $|U+U-U-U|\le Mk$ for the set $U$ of its $k$ distinct centres. See [the companion paper](../sidon-pairs/) for arbitrary distinct sums at a larger list size.

## Proof and scope

Adjacent blocks share affine projections. At a transition, one prime-square component changes at a time. A [high-moment estimate by rank](../freiman-lists/) allows each candidate its own target. A random intercept excludes imbalanced signs, and a random slope excludes unequal centre sums. Parity and a square label recover the signed positions, including in mixed sums.

Section 8 gives a second-moment proof at the scale $k^{5/2+1/h}$ for fixed $h\ge2$ and **separate columns**. Section 9 proves the joint conclusion for logarithmic windows of prime pairs on a tail at positions with enough representations. Auxiliary pairs protect the sums of rows to be filled later. The required pointwise lower bound on prime representations remains open.

## Extending prescribed entries

[Theorem 6, Sections 10–15](paper.pdf#page=12) treats **separate columns**. Let the test sets be arbitrary subsets of intervals of $k$ consecutive rows. Suppose that every such interval has at most $b$ prescribed rows, $1\le b\le k$. Keep the same local hypotheses on the centres. For a fixed nonempty finite set of integers $T$, the prescribed entries must be Sidon in each column on the prescribed part of each test set. Each free row contributes $x_i+t u_i$ in column $t\in T$, using the same $x_i$ in all columns.

For all sufficiently large $k$, the following number of candidates per free row suffices, with $C$ depending on $M,T$.

$$
\left\lceil k^2 b\max\{1,(b^2/k)^{1/3}\}\exp(C\sqrt{\log k})\right\rceil
$$

For $u_i=i$ and $T=\{-1,1\}$, negating one column gives the pair $i+x_i,i-x_i$. The cost is linear in $b$ for $b\le\sqrt k$ up to rounding, and subcubic for $b\le k^{4/5-\varepsilon}$ with any fixed $\varepsilon>0$. No claim of sharpness in $b$ is made. Fixed entries can already create a collision between mixed sums.

The projection includes a random coefficient of the row label. We count pairs of conflicts incident to a common label. When the two discrepancies are dependent, a second random unit and a sum of greatest common divisors control their joint probability. The resulting graph admits successive deletions of vertices of small degree. Restoring the vertices in reverse order gives the choices.

## Verification

| Item | Scope |
| --- | --- |
| [JointWindows](lean/JointWindows.lean) and [reader's check](checks/CheckJoint.lean) | Signed recovery from the three projected equalities, explicit parity argument and reduction for row sums of either parity |
| [WindowRulers](lean/WindowRulers.lean) and [reader's check](checks/Check.lean) | Ordinary pair recovery, finite repair for separate columns, distinct absolute distances |
| [Signed checks](checks/joint.py) | 1,913,571 rounding comparisons, 31,944 transitions, 108,192 short-window and 5,148 compressed-label pair recoveries, 8,844 insertion tests with a pending target |
| [First-version checks](checks/exact.py) | Finite scalar, rounding, transition and repair tests for the columnwise construction |
| [WindowPatchLift](lean/WindowPatchLift.lean), [WindowPatchSum](lean/WindowPatchSum.lean) and [17 axiom checks](checks/CheckPatches.lean) | Greatest common divisor sum at a fixed coprime ratio, degree and list bounds for two columns with distinct labels on each edge under the specified graph hypotheses |
| [Prescribed entries](checks/patches.py) | 26,565 forbidden entries, 13,824 transition identities, 190,080 exact interval intersections across 52 coprime ratios and 248,832 graph and multiplicity profiles |
| Paper proofs | Fourier and probability estimates, infinite selection, compressed label construction, prime application, summation over ratios and the general extension to several columns |

From the repository root with the pinned Mathlib cache available, run

```sh
lake build WindowRulers JointWindows WindowPatchLift WindowPatchSum
lake env lean paper/window-rulers/checks/Check.lean
lake env lean paper/window-rulers/checks/CheckJoint.lean
lake env lean paper/window-rulers/checks/CheckPatches.lean
python paper/window-rulers/checks/exact.py
python paper/window-rulers/checks/joint.py
python paper/window-rulers/checks/patches.py
tectonic paper/window-rulers/paper.tex
```

This research preprint has not undergone peer review. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of priority is made.
