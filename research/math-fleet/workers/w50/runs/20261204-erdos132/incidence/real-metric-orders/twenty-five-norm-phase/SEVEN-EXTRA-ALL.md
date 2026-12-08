# Seven extra sites on every stable F25 support

> **Scope correction.** See [EIGHT-DISTANCE-SCOPE-CORRECTION.md](EIGHT-DISTANCE-SCOPE-CORRECTION.md) for the eight-distance hypothesis, the retained t≤23 range, and conservative regrading. Historical aggregate coverage at t≥24 is conditional until the listed inputs have been regraded.

Let a finite real planar configuration of at least five sites have a conjugation-stable place with residue F25 on which conjugation acts by Frobenius. Normalize its top difference scale and let s count the occupied digits. Whenever n=s+7, at least two of its distinct true distances have unordered multiplicities at most n.

For nonmatching multiplicities, the previously proved inner-diameter and unit-incidence bounds in `inner-diameter-cover.mjs --profiles 7 7 --g8` leave just (4,5), (2,4,4), and (3,3,4). Running `low-support-cross-spectra.mjs` on those lines rules out all 2, 12, and 12 normalized ordered placements, respectively. The largest true internal distance is rare by the local Euclidean diameter bound, so all cross lengths would have to occur at least n+1 times.

For a matching, there are seven repeated digits of size two, with the common global diameter in all seven pairs. The leading direction and cyclic-order census excludes s≤19; on s=20,21,22 it retains 5,190, 8,843 and 2,448 marked placements before changing anchors. Apply the support-fixed finite-domain replay of SIX-EXTRA-ALL.md separately to its ring and nonaffine tangent charts. Its multiplicity grading either repeats each of the seven selected representatives at the next scale, or selects an alternative correction vector in each of the seven marked digits with common nonzero norm. The established affine alternative and full-support treatment apply as in SIX-EXTRA-ALL.md. The supports of size 23 and 24 use the independent high-support replay.

| Occupied digits | Ring transversal visits | Nonaffine tangent visits | Surviving placements |
|---:|---:|---:|---:|
| 20 | 12,233,816 | 581,792 | 0 |
| 21 | 4,591,823 | 188,552 | 0 |
| 22 | 900,210 | 32,896 | 0 |
| 23 | 126,538 | 4,224 | 0 |
| 24 | 70,992 | 2,216 | 0 |

Run `node matched-leading-census.mjs 7 7 --placements > placements.txt`, then `node matched-middle-graded.mjs 7 SIZE MODE placements.txt --fixed-domains` for each middle size and both modes. The upper two rows of support size 23 and 24 also replay with `node matched-high-graded.mjs SIZE MODE 7`. The full support case has n=32. The combined numbers are in seven-extra-receipt.json.

Together with the preceding finite cases, this completes all extra-site counts from zero through twenty-five on every support with arbitrary digit multiplicities. The statement is an ordinary, computationally checked conditional theorem.