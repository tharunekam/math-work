# Full cyclic Steiner triple systems on 133 points with exactly 133 closed planes of order 13

The eight labeled constructions in `systems.json` are complete Steiner triple systems on Z/133Z. Every pair of distinct points belongs to exactly one of their 2,926 physical lines. Each system has exactly 133 closed subsystems of order 13, comprising one full translation orbit. Six systems have the additional property that every noncollinear triple outside these planes generates all 133 points.

The first plane representative is {0,11,21,22,38,49,52,57,64,76,96,115,121}. The second is {0,7,19,38,49,58,71,76,77,79,102,106,116}. For each representative the file gives 20 common cyclic line generators and four choices of two additional generators. Translate each of the 22 triples by all 133 group elements. Each generator accounts for six distinct nonzero signed differences, and the resulting 22 difference sets partition the 132 nonzero group elements. This proves the Steiner pair property.

## Triple-generation spectrum

| Labeled constructions, in file order | Noncollinear triples generating 7 points | Generating 13 points | Generating all 133 points | Distinct STS(13) |
| --- | ---: | ---: | ---: | ---: |
| First representative, all 4 completions | 0 | 34,580 | 345,800 | 133 |
| Second representative, first 2 completions | 0 | 34,580 | 345,800 | 133 |
| Second representative, last 2 completions | 3,724 | 34,580 | 342,076 | 133 |

The last two systems each have exactly 133 Fano subsystems, in one translation orbit. All eight systems are pairwise nonisomorphic. The first four have full automorphism group C133, acting regularly. The four systems of the second family have group C133⋊C3, where the stabilizer of zero acts by multiplication by 1, 11, and 121 modulo 133.

For the first six systems, the only proper nontrivial closed subsystems are the 2,926 lines and the 133 indicated planes. Indeed, a proper closed set with s points has s≤66: multiplication by an outside point takes its s members injectively to other outside points. If s>13, then every noncollinear triple in it generates a 13-plane by the checked spectrum. Through any one of its lines the remaining points must split into sets of ten, so s is 3 modulo 10. The Steiner pair count gives s congruent to 1 or 3 modulo 6. The only candidates between 14 and 66 are 33,43,63. Counting noncollinear triples makes the number of local 13-planes s(s−1)(s−3)/1560, which is nonintegral in all three cases because 13 divides none of the three products. A closed set of size 4 through 12 would itself contain a noncollinear triple without room for the 13 points it generates.

In these six examples 1/11 of all noncollinear triples generate the required 13-point subsystem. The remaining 10/11 generate the entire space. Their exact behaviour provides positive cyclic examples and a concrete boundary for the full (133,3,13) question.

## Isomorphism and automorphism test

Each system has a noncollinear generating triple {0,a,b}. After composing with a translation in the target, any isomorphism fixes zero. The verifier tries every ordered pair of distinct nonzero images of a and b. It propagates the resulting map along every Steiner product, rejecting both inconsistent images and collisions. A surviving map is checked on every pair of the 133 points and is uniquely determined by the three chosen images. The 36 comparisons on the upper triangle give zero pointed isomorphisms across distinct systems. The eight diagonal counts are 1,1,1,1,3,3,3,3. In the latter four the three scalar maps already account for the whole point stabilizer.

Run `node verify-isomorphisms.cjs` to reproduce `isomorphisms.json`.

## Regeneration

Run `node verify.cjs` to regenerate `receipt.json`. The checker forms the full third-point operation, verifies idempotence, symmetry, cancellation, distinct third points, and the count of physical lines. It checks closure of every translate of the displayed plane. It computes the actual closure of each of the 8,580 noncollinear triples containing zero. Translation then accounts for every noncollinear triple, with factor 133/3. The checker normalizes each resulting proper subsystem under translation and counts its distinct translates directly.
