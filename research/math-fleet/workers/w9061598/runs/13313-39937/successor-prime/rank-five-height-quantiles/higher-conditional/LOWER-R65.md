# Rank-five residual bracket for support exactly 45

For the existing rank-five branch with total prime support 45, the remaining repeated prime satisfies

$
22169901989008384 < r < 2^{65} = 36893488147419103232, \\qquad r \\equiv 13313 \\pmod {39936}.
$

Here $r$ divides the previously identified 917-digit cofactor C. This is a conditional bound on that branch, not an unconditional bound for all solutions.

Start with the complete frontier at T66 and retain the previously proved upper bound. Raising to T68 for r at least (2^{66}) yielded 18,423 full vectors and 297 short rows. There were 3,477 distinct first-21 vectors and 47 newly checked sparse-alphabet primes. Eight C-type assays and three double-affine cases closed the remaining T68 rows. The T67 frontier must then be reconstructed directly using r at least (2^{65}). It has 14,314 full vectors, 3,808 distinct 21-label prefixes, and 585 short vectors of lengths 18, 19 and 20 (one, 37 and 547 respectively). The extended alphabet contains 934 labels, 39 new at this stage. All labels outside the inherited alphabet meet the same fixed-source, variable-source and residual-prime divisibility exclusions in the verifier.

Without a 21st ordinary label, the short rows impose independent high-source obligations from the A, B, F, P and C donors. At most two exceptional vertices remain when 19 ordinary named vertices are present. For eight rows needing the full two-vertex argument, the available affine shapes through T74 consist of a direct vertex dr−1 and its possible successor m(dr−1)−1, with the earlier source-consumption and valuation exclusions from the T70–T67 intervals. Running the exact paired enclosures on those eight rows gave 736 fixed-source and 544 variable-source certificate instances. None admitted a divisor of C in the residual progression.

For a list of unspent ordinary tips, let L range over products of arbitrary subsets of them. For each of F and P form K=(b^(2^v)+3)/4 mod 2^128 for all admissible exponents. The recurrence K ↦ 4K²−6K+3 fixes 1; both orbits reach 1 at v=119, so the scan treats all larger v as well. In every necessary case the enumerated values v₂(K+L) are below 128. If one known free affine tip instead enters a variable cofactor, its supplier vertex cannot enter the other cofactor. A signed residue of zero at 128 bits in the first cofactor would give exactly one of the already excluded affine congruences. Thus its charge is at most 127; the other cofactor has its independently enumerated pure-tip charge.

Write B=3329−989−v, where v is the sum of the ordinary vertex valuations in that row. For rows which still permit one small vertex, the checker establishes B−8−127−max(mF,mP)>1523, B−8−max(mF,mP)−1523≥128, and B−8−mF−mP>1523. These respectively exclude a single large extra supplying C alongside one free small vertex, require a signed congruence if C and one variable donor both require anomalies, and exclude concurrent C and fixed anomalies after canceling the small fixed secondary's normal allotment. In a saturated 20-label row the simpler B−mF−mP>1523 suffices. The binary C scan is therefore mandatory where the retained templates request it.

Eight row groups supplied 33 complete C enclosures. Across the entire 917-digit smooth-coefficient enumeration, 15,249,603 integer thresholds passed the low-modulus filters. None yielded an integer of the required progression in the narrow enclosure. The exact output per group is in binary-r65-profile-*.json. All 585 rows close, including the unique short 18-label base whose possible ordinary successors were explored recursively.

Run `node verify-lower.cjs` then `node verify-r65.cjs` in this directory after the preceding range receipts. The latter recomputes the full frontier, tip valuations, affine tests and binary enclosures directly from their pinned inputs. No prime-factor database or probable-prime assumption is used to decide the 15,249,603 threshold cases.
