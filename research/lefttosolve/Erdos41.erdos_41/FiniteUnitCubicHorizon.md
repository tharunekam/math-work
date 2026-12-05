# Complete finite unit-cubic proof source

The terminal statement `Erdos41.FiniteUnitCubicHorizon.explicit` says that every injective row on the ranks 64^8192<i≤65^8192, whose image on exactly those ranks is B₃, has a rank there satisfying i³<aᵢ. Its proof uses the unconditional one-sided finite pair-sum estimate. No assumption is imposed on the row outside the indicated rank interval.

The proof compresses all pairs of occupied ranks to a 2048-by-2048 table. The ordered-diagonal lemma sums 161 offsets and uses the exact number of locations and orientations. The monomial identities establish that each fixed diagonal has constant contribution. Quartic rank weights and test-square norms also have constant costs across ordinary bins. After compression the last comparison involves two 688880-bit integers and does not enumerate actual ranks or pairs.

Run `node verify_finite_unit_cubic_horizon.mjs` for an independent exact-integer replay of all 161 threshold inequalities, a representative product on each diagonal, and the final direct scalar comparison. Its lower square exceeds the upper bound by 89165 parts per million. The same base comparison admits the stronger rational factor 1089/1000.

The independent discrete proof in `UnitGeometricObstruction.md` provides the mathematical derivation. This source chain is awaiting pinned Lean kernel replay. The numerical JSON is a JavaScript arithmetic check and is not a Lean receipt. The full upstream assertion still requires unbounded cubic price; one bounded price threshold does not supply it.
