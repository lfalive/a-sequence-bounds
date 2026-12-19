# Simultaneous Sidon selections on overlapping intervals

lfalive · 19 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

At every positive integer $i$, choose $x_i$ from a list of integers. We want the two columns $x_i$ and $2i-x_i$ each to have distinct marks and distinct absolute distances on every $k$ consecutive rows. The choices must agree on overlaps.

## A bound with the optimal exponent

For some absolute constant $C$, the following list size is sufficient for all large $k$.

$$
k^2\exp\!\left(C\sqrt{\log k}\right)
$$

A single interval may already need $(1-o(1))k^2$ choices per list. The upper bound also holds for finitely many fixed shifts $x_i+t u_i$, with a constant depending on the slopes and on a bound for the local diameter of the distinct $u_i$.

Each pair of adjacent blocks shares a system of random affine projections. The system changes one prime-square component at a time. A [Fourier estimate by rank](../freiman-lists/) allows each candidate to have its own prescribed label, so a single choice can meet the two requirements at a transition. Rounding permits few label errors for a fixed discrepancy in the row sums. After excluding these errors, the sum and the sum of squares identify each pair.

A second proof uses only second moments for the list counts and gives $k^{5/2+o(1)}$. It selects most rows, then fills the remaining positions without disturbing the two columns. The paper also gives a consequence for logarithmic windows of prime pairs on positions with enough representations. The pointwise lower bound for the number of prime pairs remains open.

## Verification

| Item | Scope |
| --- | --- |
| [Lean module](lean/WindowRulers.lean) | Recovery of a pair of consecutive-window indices from two power sums, the finite repair lemma for integer shifts, and uniqueness of absolute distances |
| [Reader's check](checks/Check.lean) | Specialization of the repair lemma to rows with prescribed sums $2i$ |
| [Exact arithmetic](checks/exact.py) | 111,134 rounding comparisons, 864 scalar bounds, 33,615 transitions, 12,540 pair recoveries and 80,000 valid insertions |
| Paper proof | High moments, simultaneous choices on infinitely many intervals, second-moment estimates, and prime-pair application |

From the repository root with the pinned Mathlib cache available, run

```sh
lake build WindowRulers
lake env lean paper/window-rulers/checks/Check.lean
python paper/window-rulers/checks/exact.py
tectonic paper/window-rulers/paper.tex
```

This research preprint has not undergone peer review. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of priority is made.
