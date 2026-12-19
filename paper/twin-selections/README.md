# Choosing pairs with distinct subset sums in both coordinates

lfalive · 19 December 2026 · Research preprint

[PDF](paper.pdf) · [Source](paper.tex) · [中文](README.zh.md) · [Lean](lean/TwinSelections.lean) · [Checks](checks/)

Choose one ordered pair from each of $s$ rows. We want either column on its own to identify an arbitrary subset of the rows by its sum. Both projections must be injective **within each row**. The following sizes suffice in every row.

| Entries and list structure | Sufficient size | Proof |
| --- | --- | --- |
| Nonnegative integers, rows may overlap | $32s^5 2^s+1$ | Theorem 1, Lean |
| Positive integers with prescribed sums, rows may overlap | $\min(3^{s-1},32s^5 2^s+1)$ | Sections 2–4, Lean |
| Positive integers, disjoint ordered-pair lists | $Cs^3\log\log s\,2^s$ | Section 6, sufficiently large $s$ |
| Prime pairs, disjoint ordered-pair lists | $(3/8+\varepsilon)s^2 2^s$ | Section 5, fixed $\varepsilon>0$ and sufficiently large $s$ |

Disjointness in the last two rows follows from distinct prescribed sums. Different rows may still use common individual coordinates. There are prime-pair lists with distinct sums, each of size $\gg 2^s/s^{5/2}$, with no valid selection. Thus the exponential base is sharp. The results assume candidate pairs are available.

The finite proof uses independent random affine projections. The first column receives target intervals of exponentially increasing widths. The second receives them in reverse order, so that all target rectangles have equal area. A matching can assign these rectangles after projection. For primes, a grid estimate controls correlations without shifts. For general disjoint lists only the narrowest arcs use shifts, and GCD sums bound the remaining correlations.

## Verification

From the repository root, run these commands with the pinned Lean toolchain and Python 3.10 or newer.

~~~sh
lake build TwinSelections
lake env lean paper/twin-selections/checks/Check.lean
python paper/twin-selections/checks/exact.py
~~~

The Lean library imports [SidonSubsets](../sidon-subsets/lean/SidonSubsets.lean). The checker restates both finite conclusions and prints axiom dependencies. The Python checks cover finite parameter choices, the greedy difference count, affine recovery, the Hall obstruction and exact intersections of signed arcs. The asymptotic bounds and the analytic lower bound are outside the Lean formalization.

OpenAI Codex assisted in developing the arguments and preparing the text, code and checks. This preprint has not been peer reviewed.
