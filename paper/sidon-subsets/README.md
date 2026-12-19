# Sidon subsets of arbitrary sets by random affine maps

lfalive · 19 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Every set of $n$ integers contains a subset of size at least $(2/(3\sqrt3)+o(1))\sqrt n$ whose positive differences are all distinct. Equivalently, its unordered two-term sums, including doubles, are distinct. The conjectured leading constant is $1$.

For every prime $p$ set $m=p(p-1)$. A finite lower bound is

$$
(p-1)\left(\frac{n}{2m}-\frac{n(n-1)}{8m^2}\right).
$$

For example, $p=877$ guarantees at least 385 marks from any million distinct integers. Choosing $p\sim\sqrt{3n/4}$ gives the asymptotic result.

Adding an independent random translation to the compression in [Bailleul and Riblet, Lemma 2.3](https://arxiv.org/abs/2605.03181v1) makes the projected points pairwise independent. Counting the occupied intervals doubles the constant in their Theorem 2.2. For the first $n$ primes, the bound gives unconditionally the constant in their [Elliott–Halberstam application](https://arxiv.org/abs/2612.29225v1).

The argument also works for partial choices from arbitrary lists. For fixed $g$, the paper obtains the same leading constant times $\sqrt{gn}$ when each sum can occur up to $g$ times, counting unordered pairs, in any torsion-free abelian group.

## Verification

- [SidonSubsets.lean](lean/SidonSubsets.lean) proves the partial choice bound for lists of natural numbers, Ruzsa's cyclic construction and the finite integer bound for every prime $p$.
- [Check.lean](checks/Check.lean) states the conclusion in terms of distinct positive differences with an integer inequality. The axiom checks use only propositional extensionality, classical choice and quotient soundness.
- [exact.py](checks/exact.py) checks the cyclic construction at every prime below 200 and computes the three bounds on page 1 with rational arithmetic.
- The passage to the limit and the generalization to bounded counts in torsion-free groups have paper proofs.

From the repository root, with the pinned Mathlib cache available, run

```sh
lake build SidonSubsets
lake env lean paper/sidon-subsets/checks/Check.lean
python paper/sidon-subsets/checks/exact.py
tectonic paper/sidon-subsets/paper.tex
```

This preprint has not been peer reviewed. OpenAI Codex assisted with the mathematics, formalization, tests and writing. No claim of historical priority is made.
