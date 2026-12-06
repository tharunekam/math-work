# An inclusion-minimal obstruction consisting of fifteen reflected pairs

Let I = {28, 29, 30, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45}. Every four-term-progression-free subset of the integers omits **both** members of at least one pair {i,91−i} with i in I. The same holds after applying x ↦ u+dx to all thirty sites, for any integer u and positive integer d.

Otherwise choose one present member from every listed pair. The finite calculation checks all 32,768 orientations. Every orientation contains a nonconstant four-term arithmetic progression. An affine image carries that progression to a physical progression with positive step. The independent resolution proof uses 79 original progressions and 164 binary resolutions. Its Lean source is FifteenReflectedPairs.lean. The kernel run is tracked at 47668801973.

Each individual pair is necessary for this particular obstruction. Deleting any pair leaves a 14-point progression-free transversal, and the certificate supplies an explicit one for every deletion. The number of surviving orientations is as follows.

| Deleted label | 14-point progression-free transversals |
|---:|---:|
| 28 | 28 |
| 29 | 10 |
| 30 | 8 |
| 33 | 14 |
| 35 | 14 |
| 36 | 24 |
| 37 | 100 |
| 38 | 22 |
| 39 | 88 |
| 40 | 78 |
| 41 | 114 |
| 42 | 158 |
| 43 | 202 |
| 44 | 276 |
| 45 | 206 |

All sites lie between 28 and 63. There are 55 integer translates at unit spacing within [1,90] and 20 at double spacing. Thus an arbitrary progression-free subset in that interval obeys 75 such paired restrictions, independent of its size. This is inclusion minimality of the listed family. Run `node verify-minimal-fifteen-pairs.mjs` to replay the exhaustive count and direct construction checks.
