# Exact reciprocal torsion obstruction for normalized cubic power maps

W104/W23 A401119 research. This replaces the exponentially expensive epsilon=0 reciprocal line search by integer gcds, closes the interrupted r=27 case within that restriction, and strengthens the lower bound. It does not establish the registered universal H4 or any canonical residue hypothesis.

Let n be even, F=GF(2^n), r its odd part (or any odd divisor), L=GF(2^r), and let d=1+2^a+2^b with 0<a<b<n, both a,b odd. Every unit binary weight-three exponent in even degree has a unique rotation of this form: if all three bit positions have the same parity, 3 divides d and 2^n-1; otherwise rotate the unique minority-parity bit to 0. The normalization is unique (and the rotation orbit has length n), since parity under rotations is preserved or swapped simultaneously.

Choose t in GF(4) with t^2+t=1. Since r is odd, t is not in L. For v in L put V=v^(2^a), W=v^(2^b). Both odd Frobenius powers send t to t+1. Expanding the two cubic products gives the exact identity

    D_d(t+v) = (t+v)^d+(t+v+1)^d
               = 1 + v + v(V+W) + VW.

For v not in {0,1}, V,W are also neither 0 nor 1. Put u=v/(v+1). The map v -> u is a bijection from L minus {0,1} onto L* minus {1}, is its own inverse, commutes with Frobenius, and sends v+1 to u^(-1). Now

    v+v(V+W)+VW=0
    iff VW(v+1)=v(V+1)(W+1)
    iff u^(2^a+2^b-1)=1.

Thus the exact count of v not in {0,1} in this epsilon=0 line ansatz is D-1, where D=gcd(2^a+2^b-1,2^r-1). The ground cyclic multiplicative group has precisely D roots of unity of that exponent, one of which is 1. The two values v=0,1 also satisfy the identity. Hence the SINGLE affine coset t+L contains exactly D+1 inputs with derivative 1 (the cosets t+L and t+1+L are identical, not two disjoint cosets). Inputs 0 and 1 outside this coset also give derivative 1. Consequently

    diffUnif(n,d) >= D+3.

This bound requires no unit condition, distinct relative shifts, or coprimality of the relative degree and another ground parameter. For a unit exponent, D>1 excludes differential uniformity 4. Indeed D is odd, and every prime divisor of 2^r-1 for odd r is at least 7; thus D>1 gives D+3>=10. It suffices to use the largest odd divisor of n. Inversion and binary rotation transfer are available for unit exponents by prior W23/W104 results, but the direct census below does not double count inverses.

The previous rank-three delta=0, epsilon=0 ansatz is precisely this equation over the odd relative field (with t chosen in GF(4) when the shifts are odd). The previous rank-two classification excludes its unit rank-two cases; the present argument bypasses rank entirely. Even relative shifts in a compatible even ambient degree with both common shifts even are nonunit by divisibility by 3. The prior rank-three epsilon=1 case is nonunit in the compatible even extension; this work does not classify its ground-only roots.

## Exact full-degree count and orbit count

For any fixed odd r>=3 and any shifts a,b, for each s|r the number of roots u in GF(2^s)* is gcd(D,2^s-1). The number of full-degree u (and hence full-degree v) is

    H(r,D) = sum_{s|r} mu(r/s) gcd(D,2^s-1).

The element 1 cancels by Mobius inversion for r>1. Translation by 1 corresponds to inversion and has no fixed point; no odd-order Frobenius sends a nonidentity u to u^(-1), since applying it twice and using odd orbit order would fix u. Hence full-degree joint Frobenius/translation orbits all have size 2r, and their exact count is H(r,D)/(2r). This provides exact classification for every odd relative degree by integer arithmetic alone, no finite field enumeration. It recovers the earlier r=11,21,23 epsilon=0 results and zero hits in r=15,17,19,25,27. In particular the interrupted r=27 epsilon=0 search is now fully closed: 325 distinct nonzero shift pairs, 234 ground-unit pairs, zero full-degree hits, including nonunits. This is not an unrestricted derivative classification.

## Reproducible census

For odd r=3..255, all 1,373,632 unordered pairs 0<a<b<r were checked by gcd and Mobius inversion: 1,253,466 ground-unit pairs, 1,099 full-degree hits (1,016 ground-unit), 342,209,535 full-degree joint orbits across shift pairs (not distinct ambient exponents).

For all even n=4..256, all 349,504 normalized minority-parity weight-three representatives were checked, 263,875 units, 14,564 excluded by the D>1 criterion. These are exact restricted direct rotation classes, may overlap earlier exclusions, and no claim of inverse-closed count or novelty. Maximum proved lower bound in this range is 2^63+2 at n=252. The census is simple integer arithmetic, not a kernel proof.

Independent carryless polynomial field replay checked the exact coset count and derivative identity for 70 normalized pairs in n=6,10,14,18 (21,464 ambient derivative evaluations, including nonunits). In five further independently irreducible ambient polynomial models of degrees 58,66,74,86,94, roots of unity were constructed directly and every D+3 input evaluated; 3,414 equal-output inputs and 60 separation inverses for six-input candidates. The attempted degree-27 enumerative C++ search timed out before any complete output and is not counted. A corresponding algebraic helper and sample canonical PackedWitness candidate are staged uncompiled; no local Lean available. Existing degree28/30 and canonical residue priority checks remain queued. No registered destination is claimed for these auxiliary exclusions.

## Stronger result: exact entire derivative-one fibre

The odd-subfield restriction above is unnecessary for the shifted algebraic identity. Take v in all of F and keep t in GF(4). Translation x=t+v bijects F with F. The same reciprocal map on F minus {0,1} gives the exact formula, not just a lower bound:

    |{x in GF(2^n): (x+1)^d+x^d=1}| = gcd(d-2,2^n-1)+1

for all normalized cubic exponents d=1+2^a+2^b with a,b odd (unit or nonunit). The count includes t,t+1 from v=0,1. It includes x=0,1 among the reciprocal roots, so one must NOT add 2 again. Since d-2 is divisible by 3, every such unit exponent with differential uniformity <=4 necessarily has gcd(d-2,2^n-1)=3. This holds in every even dimension, including pure powers of two. Binary rotation normalization and permutation inversion transfer apply as above.

Consequently the complete restricted census of normalized cubic unit exponents through even n=256 has 73,284 exclusions from the exact derivative-one fibre, compared to 14,564 by odd-subfield restriction alone: 58,720 additional direct classes relative to that weaker criterion only. Of 263,875 units, 190,591 survive this test. These counts are not a novelty claim versus other existing W104 results. The largest exact derivative-one fibre in that range is 2^128 in n=256 with shifts (127,255). This is a closed classification of the fibre, not of every other output or of all H4 exponents.

Independent full-field replay over independently constructed irreducible polynomial models checked all 56 normalized pairs (unit and nonunit) in n=4,6,8,10,12,14, evaluating 417,488 original derivative inputs. In every case the directly enumerated set exactly equalled the reciprocal-torsion construction, not just its cardinality. Independently constructed and evaluated all 700 predicted derivative-one points for n=58, d=549764202497, with gcd(d-2,2^58-1)=699. The earlier 236-input subset is strictly weaker. The algebraic Lean helper already staged proves the polynomial identities underlying both the full and restricted result; finite cyclic group transfer and the cardinality equality are not yet Lean formalized. 
