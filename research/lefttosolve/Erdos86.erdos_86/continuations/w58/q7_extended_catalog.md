# 544 pairwise nonisometric 304-edge graphs in the seven-cube

The file `q7_extended_classes.txt` contains 544 explicit square-free subgraphs of the seven-cube with 304 edges. Since 304 is the published upper bound, each is extremal. The 180 representatives in the released Minamoto catalogue account for 180 of the 544. This establishes a lower bound of 544 on the number of extremal isometry classes. The full number remains undetermined. [Released seeds](https://github.com/minamominamoto/c4free-hypercube/blob/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b/q7_orbit_witnesses.json). [Zhou et al., upper bound](https://arxiv.org/abs/2611.27284).

## Reading and verifying the list

Every line holds one 112-digit hexadecimal integer. For direction i and lower endpoint x, remove bit i of x to obtain s. Bit 64i+s of the integer records the edge. The file SHA-256 is `d8a14f958bbebfec787e85f981b6fe63c36e9e27fec25b052de27c9cce4aec8b`.

```sh
python3 -B q7_verify_classes.py q7_extended_classes.txt
```

The independent verifier counts edges and directly checks all 672 coordinate squares for each graph. Every face has one, two or three retained edges. Three rounds of vertex color refinement using one shared palette resolve most comparisons. For the remaining 191 pairs the verifier tests every compatible image of a reference vertex and all compatible coordinate permutations, comparing the actual labelled graphs. Its complete output is in `q7_extended_audit.txt`.

## Reconstructing the classes

Of the new classes, 159 arise from replacing incident edges at a single vertex, 207 from majority templates, and 17 from four-axis templates. The star set intersects the latter two in 17 and 2 classes respectively. The majority and four-axis sets are disjoint, giving 364 additional classes. Exactly 1,657 labelled changes from the released representatives delete and insert three edges apiece, and all are vertex-star changes. There are no one- or two-edge exchanges. The exhaustive small-distance enumeration chooses a missing edge, enumerates a deletion in every square it would complete, and fills any remaining deletions before enumerating legal additions. The other three edges of distinct squares through that chosen edge are disjoint.

```sh
python3 -B q7_star_neighbors.py q7_star_new.txt
python3 -B q7_local_edits.py
python3 -B q7_template_closure.py q7_orbit_masks.json majority --seeds-only --new-masks q7_majority_firsthop_classes.txt.gz
python3 -B q7_template_closure.py q7_orbit_masks.json four --seeds-only --new-masks q7_four_firsthop_classes.txt.gz
python3 -B q7_extended_catalog.py q7_orbit_masks.json q7_star_new.txt q7_majority_firsthop_classes.txt.gz q7_four_firsthop_classes.txt.gz regenerated.txt
cmp regenerated.txt q7_extended_classes.txt
```

The matching argument and exact per-family counts are in `q7_template_firsthop.md`. A second independent matching computation tests whether any additional graph can acquire an empty face by one further move in the same five template families. Its scope and all 389,844 input-template pairs are recorded in `q7_secondhop_empty.md`. Neither search classifies all maximizers of the seven-cube.
