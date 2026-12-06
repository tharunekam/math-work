# Exact minimal obstructions for simultaneous extensions of a B₃ prefix

Let A be a nonempty finite B₃ set of natural numbers. Consider r new sites x₁<⋯<xᵣ, all above A, for 2≤r. Suppose A together with each proper subcollection of the new sites is B₃. Write kA for the sums of k old sites with repetition and 0A={0}.

The minimal obstructions have the following sizes. Each entry counts distinct signed coefficient vectors, with the last nonzero coefficient normalized to be positive. All the listed tests are irredundant.

| Number of new sites r | 2 | 3 | 4 | 5 | 6 | ≥7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Number of tests | 7 | 15 | 20 | 15 | 5 | 0 |

For a vector m of length r with every entry nonzero, set P=Σ max(mᵢ,0), Q=Σ max(−mᵢ,0). Keep exactly those vectors with mᵣ>0, P,Q≤3, subject to the following removal rule. If P=3 and every suffix sum Σᵢ≥ⱼmᵢ is nonnegative, discard the vector. Each remaining vector supplies the old-sum test

    Σ mᵢ xᵢ ∈ (3−Q)A − (3−P)A.

The simultaneous extension fails to be B₃ exactly when at least one test succeeds. For an unrestricted batch, apply this criterion by increasing subcollection size, starting with the individual insertion checks. Subsets larger than six require no new tests. At size two this specializes to SevenPairCompatibility.md. At size three it gives the fifteen concrete rows in the witness ledger.

## Proof of completeness

Take two distinct unordered triples with equal sums. Cancel any common elements, and then pad both shorter sides with the same old site until they have length three. Each new site must have nonzero net multiplicity, since otherwise this procedure would give a nontrivial collision in a proper subcollection. Interchange the two sides so that xᵣ has positive coefficient. The remaining old slots give exactly the displayed test, with P and Q at most three. Conversely each hit constructs two equal-sum triples, distinct because mᵣ>0.

When P=3 and all suffix sums are nonnegative, Abel summation gives

    Σ mᵢ xᵢ = (3−Q)x₁ + Σⱼ₌₂ʳ (xⱼ−xⱼ₋₁) Σᵢ₌ⱼʳ mᵢ > (3−Q)x₁.

The final summand is positive. The old difference set in this case is simply (3−Q)A, and its elements are at most (3−Q)x₁. Thus every removed pattern is impossible. An r-site coefficient vector uses at least r of the six available triple slots. The six-site patterns are exactly five order-compatible equalities between complementary triples of six distinct new sites.

## Proof of irredundance

For each remaining vector use distinct real variables for the positive and negative old slots and for the new sites. Add an unused old site when there are no old slots. Let L be the signed difference, including the old variables. One may choose ordered positive sites, with every old site below the new ones, so that L<0. When P<3, take all new sites near a common large T, positive-side old sites near zero, and negative-side old sites near T below the smallest new site. The leading contribution is (P−3)T. When P=3, increase the gap just before a negative suffix sum, sending that term to negative infinity. Arbitrarily increasing the last new site then makes L positive in either case. The hyperplane L=0 therefore contains a relatively open set of correctly ordered assignments.

Every other equal-triple relation cuts a proper subspace of this hyperplane unless its signed integer vector is proportional to L. The coefficient vector of L is primitive. Each occupied old slot is a distinct variable with coefficient ±1. Without old slots a primitive entry of magnitude one is forced: three or more nonzero multiples of a common divisor ≥2 cannot fit in two three-slot triples, and the only two-site possibility ±3 cannot survive the strict-order removal rule. Both sides of L use exactly three slots, so an integer multiple with magnitude ≥2 cannot occur between two triples. Consequently a generic rational point on L=0 avoids all collision relations other than ±L. Clearing denominators gives a natural-number example with exactly one pair of distinct unordered equal-sum triples. That pair uses every new site and no other test can reject the example.

The finite ledger provides such an independently checkable integral witness for each of the 62 patterns. The script enumerates all coefficient vectors, produces integer witnesses, and directly enumerates every unordered triple in each witness set. Each witness has exactly one colliding pair and exactly the advertised coefficient vector. The three-site verification additionally compares the fifteen tests against 214,165 direct insertion checks from every nonempty B₃ subset of [0,13], with individually and pairwise admissible candidates through 42. It finds 120,197 simultaneous failures.
