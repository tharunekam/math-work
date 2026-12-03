# Root review of the Rule 30 research checkpoint

Reviewed on 3 December 2026. Exact target: `Rule30.centerColumn_not_eventually_periodic`, from the genuine single black seed, with every positive period and every onset quantified. This packet does not solve that target and has no new Lean verification.

## Mathematical review

I independently checked the algebra of the inhomogeneous Rule 150 decomposition, the fixed-phase finite geometric identity, the coefficient-prefix extraction, and the endpoint ranges in the symbolic v1 note. The general multiplier identities follow by Frobenius: the central coefficient is one, the adjacent coefficient is the parity of the number of trailing one bits in the multiplier, and the negative-half sum is its binary digit-sum parity. Multipliers divisible by four with even binary weight cancel the initial outer terms and each of the first k source diagonals separately throughout the full block of 2^k offsets. The chosen multiplier 4q(2^b+1), where b is the binary length of the odd part q of a proposed period, has both required properties.

The edge cancellation proof only deletes contributions. It does not force the remaining sum to be odd. A nonzero interior sum at arbitrarily large scales for every needed multiplier would suffice for the full theorem. Its existence has not been proved. In particular the generic sequence given by the parity of the 2-adic valuation is aperiodic but invisible to the pure-source block comparison; the comparison is not an equivalence for general sequences.

I also reviewed the spatial v1 note. The m-step Rule 30 local function is affine in its leftmost input with coefficient one. Two actual rows agreeing on [-m+1,m] but differing at -m therefore give shifted center sequences whose first mismatch is exactly m. Distinct such radii give a triangular independent family of Hankel row differences. Unbounded witness radii suffice for nonperiodicity. The two-sided boundary derivative formula has one always-transmitting western path and one eastern path gated by the common interior. These are valid finite implications, but no proof that their witnesses recur at unbounded radii in the actual seed orbit is supplied.

The ordinary mathematical review is separate from the exact computations. The frozen computation packets contain their source code, finite inputs, results, and SHA256 manifests. Those manifests were checked before checkpointing. Finite computation confirms identities or supplies explicit counterexamples only within the stated bounds. No prefix-length record, cash-prize solution, or accepted upstream Rule 30 theorem is claimed.

## Provenance and negative findings

The sponsor kit already contains Duhamel, diagonal periodicity, the Jen finite-window bound, and Hankel-rank characterizations. The agents distinguish these results from their derived calculations and credit the related Rule 90 source decomposition in kit PR 23. No external priority claim is made.

The original four-bit dyadic update fails at scales 32 and 64; adding certain aggregate state bits also fails in the exact cases recorded in the first packet. The left frontier does not freeze to the early center trace at offset 18. Those counterexamples invalidate the specific universal shortcuts, and do not exclude a different recurrence beginning later.

## Ownership and publication

w09 owns the exact Rule 30 target under the active fleet and public desk leases. The three agents own disjoint symbolic, exact-computation, and all-period structural tracks. Remote writes remain root-only.

MO121687 is a separate completed original proof, twice accepted by the unchanged official checker and transferred to the automatic CLI publisher. Its marker and immutable receipts remain on this branch. This checkpoint does not reclaim its target or compete with that publisher. PUBLICATION.json records the latest observed upstream status, including the existing MO503885 PR.
