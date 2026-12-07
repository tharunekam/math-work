# Five-colour two-deletion classification through ten sites

This computation proves the finite induction from a six-site upper catalogue and 31 seven-site obstructions to the nineteen ten-site words. It retains complete labelled edge-colour words, rather than relying on deletion histograms. Its output does not itself prove Euclidean realizability or constitute a Lean kernel receipt.

## Replay

```
node verify.mjs inputs.json replay.json
```

The self-contained input stores original zero-based row IDs from the pinned primary `L6.json` through `L10.json`. Each retained word has entries in 0 through 4. Files and the original release hashes are identified in `manifest.json`. The 30 exact-five seven-site forbidden words correspond to the signed Gram identities in sibling `seven-exclusions/`. The remaining four-colour obstruction is the already signed catalogue entry 5470. Vertex order is lexicographic on pairs i<j.

## Exhaustiveness

Take any n-site colouring in a hereditary physical family. Its first n−1 vertices and the chart obtained by deleting vertex n−2 are both isomorphic to prior retained charts. Fix the first in its canonical coordinate labelling. Delete each possible vertex in every prior chart. For each common (n−2)-site pair, enumerate every colour permutation and site bijection preserving every old edge. Transfer the missing site's spoke to the canonical labels and attach the one remaining undetermined edge in all five hues. This procedure includes charts that do not use a hue on the shared face, since it enumerates all five hue permutations. It includes every labelled extension up to permuting sites and hues.

For each candidate remove each remaining site, rejecting if that face is absent from the preceding positive list. The two generating deletions already have witnesses. Check each surviving word by exact graph isomorphism against the supplied positive and signed-negative lists. The invariants used to index these tests restrict the search to degrees and colour-degree multisets that every isomorphism preserves. Every accepted isomorphism is verified on every pair.

| Sites | Previous charts | Labelled gluings | Surviving positives | Signed exclusions | Uncovered | Positive classes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 1620 | 366305 | 3110 | 204 | 0 | 398 |
| 8 | 398 | 14660 | 1121 | 0 | 0 | 157 |
| 9 | 157 | 3540 | 445 | 0 | 0 | 57 |
| 10 | 57 | 990 | 140 | 0 | 0 | 19 |

Among the 140 labelled positive ten-site extensions, exactly 13 have maximum multiplicity at most 13. Eight have sorted multiplicities (3,8,9,12,13), one (5,10,10,10,10), and four (9,9,9,9,9). Counts refer to the labelled extension checks. An independent proof that each physical twelve-site deletion lies in one of those histogram classes requires a physical proof of the stated six-site and seven-site premises and formal soundness of this finite computation.
