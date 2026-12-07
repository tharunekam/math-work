# Hereditary coverage from colour and neighbour-degree profiles

For a common face with each hue named, record at every vertex its vector of degrees by hue. Refine that profile with the multiset of pairs consisting of an edge hue and the degree vector at the other endpoint. A site isomorphism with a fixed hue permutation preserves these vertex profiles. If an additional site is attached, the multiset of attachment hues restricted to each profile class is also preserved. The ordered pair count for each triple (first spoke hue, second spoke hue, old edge hue) is another invariant.

For each pair of candidate common faces, this replay tries every hue permutation. Inside each equal-profile block, it allows every rearrangement of attachment hues. It retains assignments with the required pair-incidence counts and makes no demand that a particular rearrangement preserve other edges. Thus it enumerates a superset of all true glued spokes, using degree vectors, multisets and 125 pair counts. It detects impossible deletions solely by the mismatch of an invariant with every prior chart; no negative graph-isomorphism decision discards a candidate. Every final positive or negative orbit receives an actual edge-by-edge isomorphism witness in the solver. The geometric premises and source attributions are those of the companion README.

| Sites | Prior charts | Candidate spokes | Completions | Rejected by a deletion profile | Positive | Signed negative | Uncovered |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 1620 | 73261 | 366305 | 362991 | 3110 | 204 | 0 |
| 8 | 398 | 3155 | 15775 | 14654 | 1121 | 0 | 0 |
| 9 | 157 | 710 | 3550 | 3105 | 445 | 0 | 0 |
| 10 | 57 | 198 | 990 | 850 | 140 | 0 | 0 |

```
node verify_profiles.mjs inputs.json profile-replay.json
```

The file digest of the exhaustive transcript is `77af1e3480518efa008896a895688ad34dc8613ef0fb580329a500a2272e18ab`. This is an exact computational profile classification. A stock Lean proof for the full induction still requires the generic invariant transport and numeric certificates for these complete finite loops.

The `embeddings` field for each stage stores every terminal witness as [prior row ID, base-five spoke word, signed flag, final class ID, packed vertex map, packed hue map]. Both maps use four bits per value with the map of zero stored in the least significant nibble. Direct replay checks injectivity and every pair. All 5,020 final embeddings were independently decoded and checked, including every signed negative terminal.
