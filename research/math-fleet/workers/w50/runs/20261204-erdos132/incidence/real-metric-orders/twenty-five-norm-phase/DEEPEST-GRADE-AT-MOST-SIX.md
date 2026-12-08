# A stable one-rare configuration has at most six deepest hues

In the notation of DEEPEST-GRADE-AT-MOST-EIGHT.md, the deepest valuation grade actually supports at most **six** true distances. A parent at this grade always has distinct digits. The global diameter is the unique possible rare true distance, and every other true distance at the grade occurs at least n+1 times across the collection.

## Excluding eight

Seven abundant lengths would force some parent of size at least sixteen: the total deepest raw mass exceeds 7n while binom(m,2)≤7m for m≤15. All sixteen-site distinct-digit models on at most eight physical distances are recorded in SIXTEEN-CLASSIFICATION.md. Their exact squared spectra are the following, up to scaling. Put A={1,3,4,7,9,12,13}.

| Spectrum | Number of 16-site models |
|---|---:|
| A | 2 |
| A∪{16} | 127 |
| A∪{19} | 6 |
| A∪{21} | 1 |

Compute these directly from the 136 coordinate lists with `node deepest-eight-sixteen-models.mjs`. At orders 17–19 the complete stable ≤8-colour list has only A∪{16}; larger parents cannot have eight colours. If a sixteen-or-larger parent uses eight hues, it fixes the global eight-hue palette to one of these three full sets. In each set no three chords u,v,w can satisfy 12(2uv+2vw+2wu−u²−v²−w²)=uvw. Thus every site in every parent has at most two neighbors at square 12. Its total edge count is at most n, and the strictly larger palette member 13 shows this gives a distinct second rare distance.

Otherwise, all parents of size at least sixteen are the two sixteen-site models on A. Their scales agree: two seven-subsets of an eight-element set share six values, while unequal positive scalings of A intersect in at most three. The global palette therefore lies in A∪{q} for one unknown positive q. The two large models have square-12 frequencies 4 and 6, so each satisfies binom(16,2)+2 f₁₂≤9·16. For m≤15, if no site has three square-12 neighbors then f₁₂≤m and binom(m,2)≤7m. If a site does have three such neighbors, A is a subset of H from the previous theorem. Its four-pin result gives m≤11 and binom(m,2)+2 f₁₂≤10m−24≤9m. This proves the inequality in every parent.

Summing would give E+2Σf₁₂≤9n, whereas seven abundant lengths require E≥7(n+1)+1 and square 12, strictly below square 13, also requires f₁₂≥n+1. Thus eight is impossible.

## Excluding seven

With six abundant hues, E>6n and some parent has size at least fourteen. The unrestricted bounds g(6)=13 and g(7)=16 force that parent to have 14–16 sites and to realize the entire seven-hue palette. The complete seven-distance classification at these orders (Amit–Claude, g7-v1) gives 81 lattice records at order 14, fifteen at order 15 and the two extremizers at order 16. Every one has the squared spectrum A up to scale. Source coordinates at the frozen revision f60293a1805d5574a842e128c09d9d1d884dc78c are seven-distances/fourteen/result.json and seven-distances/fifteen/result.json of alonamit1729/planar-distance-sets. Their lattice spectra are verified directly from the input censuses. The sixteen-site list above checks the two cases at that cardinality.

The remaining circular cases are the regular 13-gon with center, regular 14-gon, regular 15-gon or regular 15-gon minus a vertex. For 13 and 14 the quotients of consecutive oriented side vectors give a primitive root of unity of order 13 or 14, incompatible with the residue norm-one group of order six at a place above five (prime-to-five torsion injects). The 15-gon has a primitive fifth root among its rotations. Its reduction is one, while its primitive third root reduces nontrivially. Among the fourteen or fifteen present rim vertices there are pairs in the same class of exponent modulo three, with positive extra valuation, and pairs in different classes with unit difference after radial normalization. Thus its nonzero differences have at least two valuations, excluding a deepest parent with distinct normalized digits. This check uses only actual differences; translating or rescaling the realization does not change their valuation spread.

Consequently the global seven-hue palette is A. Its squared level 12 has no three-neighbor pin by the same elementary three-chord equation above. The degree-two count summed over all parents contradicts abundance of that nonmaximal length. This completes the all-size reduction to at most six terminal hues. The condition concerns a hypothetical one-rare configuration on the normalized stable chart.
