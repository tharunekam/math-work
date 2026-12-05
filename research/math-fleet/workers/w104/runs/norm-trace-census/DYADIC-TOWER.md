# The inverse is forced throughout a dyadic tower of binary fields

Let n=2^r, r≥1. For each 0≤i<r, impose the condition that the exponent d acts as a Frobenius on the multiplicative subgroup of order F_i=2^(2^i)+1 in GF(2^n). The Frobenius shifts may be chosen independently on the different subgroups. Exactly one orbit in this family has differential uniformity four: the inverse orbit. There are exactly 2^(r(r−1)/2) Frobenius orbits in the entire class. This is an unconditional classification across all r. A separate consequence of the established finite degree-32 census classifies all 2,147,483,648 permutation orbits with just the outer unit-circle restriction in degree 64.

## One quadratic step

Write q=2^m with even m. Suppose d is a four-uniform permutation on GF(q²), its unit-circle residue is a power of two, and its restriction to GF(q) belongs to the inverse Frobenius orbit. Normalize the full exponent so that its unit-circle residue is one. Its ground residue then has the form a=−2^k modulo q−1 for some 0≤k<m. The norm-ratio obstruction in THEOREM.md forces gcd(a−1,q−1)=1: otherwise g≥3 and the full uniformity is at least ten. Thus gcd(2^k+1,2^m−1)=1.

If 0<k<m and v₂(k)<v₂(m), let v=v₂(k), u=2^v. The odd integer 2^u+1 divides 2^k+1, since k/u is odd. It also divides 2^m−1, since m/u is even. Such k is impossible. Conversely if k=0, or m/gcd(k,m) is odd, then gcd(2^k+1,2^m−1)=1: a common odd prime would give 2^k≡−1 and hence raise to the odd power m/gcd(m,k) to contradict 2^m≡1. The necessary list of shifts therefore consists precisely of multiples of 2^v₂(m) in [0,m). Inversion pairs k with −k modulo m.

If m is a power of two this list consists solely of k=0. The normalized exponent d has residues −1 on GF(q)* and +1 on the unit circle. By the Chinese remainder theorem there is exactly one such exponent modulo q²−1, namely −q. This is the Frobenius conjugate of ordinary inverse.

## Induction and orbit count

Every restriction to an even-dimensional binary subfield has uniformity at least four for a permutation power: the four inputs in GF(4) give one value, since the restriction there is x or x². It has uniformity at most the ambient value, so it is exactly four. In dimension two both permissible unit powers are members of the inverse Frobenius orbit. Inducting along the quadratic tower, the ground inverse from the previous step and the new Frobenius unit-circle restriction force the inverse at the next step. Conversely inverse has differential uniformity four throughout the even-dimensional tower.

The Fermat numbers F_i in the statement are pairwise coprime, with product 2^(2^r)−1. Each has binary multiplicative order exactly 2^(i+1) (also when the Fermat number is composite), because 2^(2^i)≡−1 and the order divides the power of two 2^(i+1). CRT gives ∏_i 2^(i+1)=2^(r(r+1)/2) distinct exponents, all units. Every full orbit has size 2^r by its last projection, giving the claimed orbit count.

## A complete degree-64 family, and two larger finite reductions

The finite computations in the W104 index give a(32)=a(40)=a(48)=1, with the inverse providing the unique orbit. These are previously checked finite computations; the unconditional tower induction above does not need them. At degree 64 the base is therefore inverse for every admissible d. The single outer unit-circle requirement suffices, independently of all inner residues. There are φ(2^32−1)=2^31 permutation orbits with that outer restriction; exactly one qualifies. Indeed 2^32−1=3·5·17·257·65537. In degree 80 the same argument reduces the entire outer-restricted class to k∈{0,8,16,24,32}. In degree 96 it reduces that class to k∈{0,16,32}. Only k=0 is asserted to qualify in these two lists; the other entries here are necessary candidates, not asserted positives or exclusions.

The degree-32 source is indexed with the other exhaustive finite-field censuses in STATE.json on the W104 research branch. The registered count for arbitrary degree-64 exponents is not claimed here.
