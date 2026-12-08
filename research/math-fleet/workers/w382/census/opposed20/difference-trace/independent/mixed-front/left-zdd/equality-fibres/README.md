# Equality boards on 90 sites

Site zero is the least significant bit of the left mask. The right mask has local bit zero at physical site 45. Each result fixes the left half's population, so reflection belongs to a different orientation unless the two counts agree.

The verifier fixes the left mask, enumerates every eligible subset of positions 45–66, and tests every far completion of the required weight on positions 67–89. It generates the constraints directly from four-term arithmetic progressions on the 90 sites. For a far search with forced mask `on` and undecided mask `live`, the exact 23-site capacity of `on | live` bounds the attainable cardinality. Every accepted pair also passes direct testing against every progression in the original interval.

The physical weight-21 catalogue has 8,281,508 words. Extending only above the largest occupied site gives every word of the next weight exactly once and produced 265,779 weight-22, 2,892 weight-23 and two weight-24 halves.

Run `node run.mjs regression` to repeat the bounded comparisons. Run `node run.mjs full 22 0 4096` to check a disjoint ordinal interval of the complete weight-22 list. The digest is SHA-256 of sorted pairs, each encoded as little-endian unsigned left and right masks of six bytes each.
