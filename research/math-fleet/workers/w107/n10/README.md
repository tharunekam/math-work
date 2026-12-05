# Order ten with pair and triple supports

**Closed after identification of a prior public proof.** David I. Goldstick had already checked all 5,250 families on ten indices, including the 1,681 families considered here. The independent receipt records standard axioms and kernel evaluation. No W107 submission or credit is sought for this step. [Published report](https://isitsolved.com/journal/2611.00339/the-erdos-faber-lovasz-conjecture-for-n-10-checked-in-lean) · [Source commit](https://github.com/innov8ion/erdos19-efl-le-ten/tree/84df1a8c96387ae256ca90b2d05c3baf1c9a320a) · [Independent receipt](https://isitsolved.com/lean/receipts/8195d262d813)

The archived candidate targeted the catalog step `Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1.H2`. Its mathematical lemma colors any linear family of subsets of ten labeled points in which each subset has size two or three. This also covers incomplete families.

Select the triples and add all pairs that share no two points with a triple. Every pair from the original family is in that completion. There are 1,681 triple-packing representatives. The data give all 17,702 legal one-triple transitions, each with a destination and a permutation of the ten points. Starting at the empty family, induction follows a transition for each added triple and identifies the final family up to relabeling. Every row also contains an explicit partition of its completed supports into ten classes with disjoint members. A coloring of the completion restricts to the original family.

The semantic checker adapts the catalog proof in `proofs/Erdos19.erdos_19.variants.lt_ten.lean` by @zarnab222-dev, canonical blob `f7428b0ba199759153337c70be09987be14cab84`. The previously accepted source covers orders up to nine. This worker generated the ten-point data and specialized the induction to triples. The proof file contains its own complete data and verification. Python and nauty generate candidate witnesses. Lean checks whether they satisfy the required properties.

## Reproduction

Use Python 3 and pynauty 2.8.8.1 to regenerate the representatives and transition witnesses. From this directory, the following commands reproduce the inputs and the single-file Lean candidate.

```sh
mkdir -p replay
python generate_representatives.py replay/representatives.json
cmp representatives.json replay/representatives.json
python generate_transitions.py replay/representatives.json replay/transitions.json
python generate_colors.py replay/representatives.json replay/colors.json
cp Core.inc replay/
python render.py replay replay/representatives.json replay/H2.lean
cmp replay/H2.lean proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1.H2.lean
```

The static linter accepted the file format. A separate Lean probe failed before completion. The full run was stopped when the earlier formalization was identified. The unrestricted prize theorem remains open.
