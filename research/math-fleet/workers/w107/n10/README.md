# Order ten with pair and triple supports

The candidate proves the catalog step `Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1.H2`. Its mathematical lemma colors any linear family of subsets of ten labeled points in which each subset has size two or three. This also covers incomplete families.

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

The candidate was checked by the upstream static linter. Its official kernel verdict is recorded separately when available. The unrestricted prize theorem remains open.
