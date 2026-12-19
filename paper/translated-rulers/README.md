# Sliding Sidon sequences with independent block translations

lfalive · Research preprint · 19 December 2026

[PDF](paper.pdf) · [LaTeX](paper.tex) · [中文](README.zh.md) · [Citation](CITATION.cff)

For a window length $H\ge2$, split the nonnegative indices into blocks of length $H$. A formula gives odd residues modulo $256H^2$. Each block may independently take any of $8H^2$ translations. Every consecutive window stays Sidon in all eight columns $x_i-di$ with $0\le d\le8$ and $d\ne4$. For the two slopes 0 and 2, this gives two rulers with prescribed row sums $2i$ after lifting to integers.

A single extra bit records the parity of the block number. It determines how many entries on each side of a sum come from the second block. Once the translations cancel, a quadratic residue recovers the pair of indices. The modulus and number of translations are both of optimal order.

For lists of possible entries, one may instead make each block depend on the previous translation. This works when each list misses at most $80H+7$ odd classes modulo $256H^2$. This is a condition on residue coverage. The [companion paper on arbitrary lists](../window-rulers/) addresses a size condition.

## Verification

- [Lean](lean/TranslatedRulers.lean) proves separation for all eight slopes, the size of the translation set, oddness and distinctness of the labels.
- [A reader's check](checks/Check.lean) specializes to the two columns and prints the axiom dependencies.
- [Integer enumeration](checks/exact.py) checks every relative translation and start in a common period for $2\le H\le6$ and the least prime above $H$. There are 697,600 independent cases and 3,740,672 sequential cases.
- The sequential rule, the bounds on the parameters and the generalization to other fixed slopes are paper proofs.

From the repository root with the pinned Mathlib cache available, run

```sh
lake build TranslatedRulers
lake env lean paper/translated-rulers/checks/Check.lean
python paper/translated-rulers/checks/exact.py
tectonic paper/translated-rulers/paper.tex
```

This preprint has not been peer reviewed. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of priority is made.
