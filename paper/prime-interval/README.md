# Disjoint prime pairs for 25,000 prescribed sums near a billion

[Read the paper](paper.pdf) · [中文说明](README.zh.md) · [Reader's check](checks/Check.lean) · [Lean sources](lean/) · [Citation](CITATION.cff)

Choose any list of up to **25,000 even numbers** in the central interval. Even if the same target occurs many times, it is possible to represent every entry by two primes using **50,000 distinct primes** for a full list. Every prime lies between 486,539,265 and 553,648,127 inclusive.

| Even targets, both ends included | Number of targets | Minimum certified ordered count per target | Guaranteed list size |
| --- | ---: | ---: | ---: |
| 1,006,632,960 to 1,073,741,822 | 33,554,432 | 100,000 | 25,000 |
| 989,855,744 to 1,098,907,646 | 54,525,952 | 22,000 | 5,500 |

Each total counts the admissible first primes. A pair of different primes contributes in both orders. The choice theorem rules out repeated endpoints, including equality within a pair. A large integer square counts the representations simultaneously. Lean checks that the sieve leaves only primes, that no carries mix adjacent coefficients, and that five bit masks certify the required lower bounds.

This finite computational note makes no claim of historical priority. The variant with a preassigned forbidden set is a paper corollary. The count bounds and both list guarantees are proved in Lean.

## Reproduction

Use the pinned Lean and Mathlib versions at the repository root, with Python 3. No additional Python packages are required.

```sh
lake exe cache get
lake env python paper/prime-interval/checks/verify.py
```

Append `--replay` to repeat the kernel check of the nine modules over Mathlib. The script compiles the sources in a temporary directory with a raised integer size limit. It uses Lean directly to avoid generating C source for hundred-megabyte numerals. Allow several minutes, several GiB of RAM and at least 2 GiB of temporary space beyond the normal Mathlib installation. This large check is separate from the default build.

[Check.lean](checks/Check.lean) restates the central claims and prints the dependencies of four theorems. [Replay.lean](checks/Replay.lean) rechecks the extension declarations and looks up the four main results in the replayed environment. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The Lean kernel and its arithmetic remain in the trust base.

OpenAI Codex assisted with the mathematics, proofs, checks and manuscript. This is an unrefereed preprint.
