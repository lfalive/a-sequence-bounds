# Extending two Golomb rulers with prescribed row sums

lfalive · 18 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

How many choices can fail when appending a pair with a fixed sum to two Golomb rulers? Each column separately excludes at most $(d^3+d)/2$ first marks. Some exclusions coincide for every choice of old marks. The paper counts the coincidences and constructs examples attaining the resulting bound.

Let $R$ be the set of $d$ distinct nonzero even differences between old row sums and the new total. Write $C(R)$ for the number of unordered pairs drawn from $R$, repetitions allowed, whose sum lies in $R$ or is zero. Over all even new totals and all admissible old rulers with these offsets, the maximum number of failed positive splits is $d^3+d-C(R)$.

| Placement of old rows | Saving at a fixed size | Failed splits at $d=26$ |
| --- | --- | ---: |
| Equally spaced on one side, starting one step away | $\lfloor d^2/4\rfloor$ | 17,433 |
| Equally spaced on both sides, counts differing by at most one | $\lfloor 3d^2/8\rfloor$ | 17,349 |

Sharpness concerns extending a given pair of rulers with an arbitrary list of integer splits. The paper also gives a sufficient bound for a sequence of overlapping windows. A prime representation theorem would require additional arithmetic input.

## Verification

- [PairedRulers.lean](lean/PairedRulers.lean) proves the exclusion bound and list extension for row sums satisfying the additive identities in `EqualSums`. These include offsets $2j$ and $-2j$.
- [Check.lean](checks/Check.lean) states the one-sided result for $2j$ directly in terms of the Sidon property before and after insertion. The axiom check uses only propositional extensionality, classical choice and quotient soundness.
- The arbitrary-offset formula, sharpness, optimal placements and sliding application have paper proofs. [extremizers.py](checks/extremizers.py) independently enumerates exact integer examples, including both one-sided directions and balanced placements through $d=40$. The 1,402 finite tests supplement the proof.

From the repository root, with the pinned Mathlib cache available, run

```sh
lake build PairedRulers
lake env lean paper/paired-rulers/checks/Check.lean
python paper/paired-rulers/checks/extremizers.py
tectonic paper/paired-rulers/paper.tex
```

The manuscript is a preprint. OpenAI Codex assisted with the mathematics, formalization, tests and writing. No claim of historical priority is made.
