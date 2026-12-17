# A thin partition of the primes for simultaneous Goldbach representations

lfalive · 17 December 2026 · Research preprint

[Read the paper](thin-primes.pdf) · [LaTeX](thin-primes.tex) · [中文说明](../../docs/thin-primes.zh.md) · [Citation](CITATION.cff)

A prime receives one permanent label. Every class is thin, and a growing initial segment of classes works simultaneously for each eligible target. The word *eligible* refers to the local representation count in equation (1). The result allows exceptional even numbers.

## What is verified

| Manuscript | Evidence |
| --- | --- |
| Theorem 1, simultaneous transfer and survival after deletions | [ThinPrimes.transfer](../../ThinPrimes.lean) includes the interval and central-band conclusions. [CheckThin.lean](../../scripts/CheckThin.lean) independently restates the interval claim. |
| Proposition 2, a localized almost-all estimate | Classical argument using Siegel–Walfisz, exponential sum bounds and mean-square estimates on pages 3–4. Paper proof only. |
| Corollary 3, a single exceptional set | The deduction on page 4 uses Proposition 2. Paper proof only. |
| Proposition 4, sizes, packing and low multiplicity | [ThinPrimes.cost, capacity and low_multiplicity](../../ThinPrimes.lean). The subsequent discussion of the global scale is on paper. |

The direct probabilistic proof uses independent labels. The formal proof constructs a binary partition and selects a depth for each prime. These prove the same transfer statement by different arguments. All formal files in this project depend only on Mathlib and its ordinary dependencies.

## Reading the proof

1. [Splitting](../../ThinPrimes/Splitting.lean) counts matchings in random subsets, controls both children, and passes from a finite set of rows to a single hierarchy by compactness.
2. [Intervals](../../ThinPrimes/Intervals.lean) embeds all interval and target pairs into the hierarchy and controls the size of every cell.
3. [Labels](../../ThinPrimes/Labels.lean) assigns permanent labels, proves interval transfer and bounds the counting function of each class.
4. [ThinPrimes](../../ThinPrimes.lean) combines the results and proves the upper bounds by counting pairs.

From the repository root, with the pinned toolchain and Mathlib cache installed, run

```sh
lake build ThinPrimes
lake env lean scripts/CheckThin.lean
tectonic paper/thin-primes/thin-primes.tex
```

The check reports the axioms of four declarations. No conjecture on zeros of L-functions is used. The constants in the theorem are sufficient for the proof and have not been optimized. See §5 for connections with Granville and with Erdős and Nathanson. The manuscript makes no priority claim.
