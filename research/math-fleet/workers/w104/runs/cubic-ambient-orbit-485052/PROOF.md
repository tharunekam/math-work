# Exact restricted binary weight-three census: dimensions 48, 50, 52

Continuation of W23/W104, previous cubic ambient census 1f85b7c5b2f8419fa716996947b59be30bd447fb. This is not the unrestricted theorem or an official filing.

## Exhaustive coverage

Let N=2^n-1, n even, d with exactly three binary ones. All three positions of the same parity give a multiple of 3, hence a nonunit. In the other case rotate the unique minority-parity position to bit zero, obtaining d=1+2^a+2^b with a,b odd and 0<a<b<n. Rotation multiplies the exponent by 2 modulo N, and is output Frobenius, preserving differential uniformity and being a permutation. A separate Python audit enumerates every three-element subset of bit positions and computes the normalized unit sets, rather than relying on this parity argument or on counts.

| n | normalized mixed-parity triples | nonunit | torsion excluded | direct search excluded | classical retained | unit orbit coverage |
|--:|--:|--:|--:|--:|--:|--:|
|48|276|144|102|30|0|132/132|
|50|300|26|35|238|1|274/274|
|52|325|84|85|155|1|241/241|

Only classical Kasami 13 in degree 50 and Bracken–Leander 67117057 in degree 52 are retained, using the known positive theorems. Every other unit class has six distinct inputs for a common derivative output. This includes the torsion cases, where six actual ambient inputs are also constructed and checked. Inverse permutation uniformity agrees by mapping each input x of D_1 f(x)=b to f(x)/b, for b nonzero, giving D_1 f^{-1}(f(x)/b)=b^{-d^{-1}}. Replaying every direct and inverse certificate is independent of this argument.

## General relative-trace sieve used for the last residual

Write q=2^m and F=GF(q^2), K=GF(q), T(x)=x+x^q, A=2^a and B=2^b. In characteristic two,
D(x)=1+x+x^A+x^B+x*x^A+x*x^B+x^A*x^B.
For any x of trace c and u in K, expansion gives the exact binary linear identity

T(D(x+u))+T(D(x)) = (c^A+c^B)u + (c+c^B)u^A + (c+c^A)u^B.

Thus a prescribed derivative trace s is solved on each trace-c coset by one binary affine linear system, not by enumerating the entire ambient field. Both 1 and c are in the kernel of its homogeneous map, so for c not 0 or 1, its rank is at most m-2. For s nonzero, translation by 1 preserves the derivative, whereas translation by c conjugates the derivative and changes its value by s. In particular each soluble coset contains an exact four-element orbit for the subgroup spanned by 1,c; quotient representatives must still be tested for coincident full derivative outputs. This is a sieve, not a universal exclusion theorem.

For the last residual (n,a,b)=(50,13,39), set s=1 and solve these systems, keeping full outputs modulo Frobenius rotations. After 29175 trace candidates, 6387 soluble systems, and 29197 enumerated points, find the three representatives 241418741156373, 237738468625052, 964663627282794 and their translates by 1. The common output in the original d=1+2^13+2^39 model is 541515880784704, polynomial modulus 1125899906842653. Each equality is independently replayed using carryless polynomial multiplication and exponentiation; no claim rests on a failed search.

## Evidence

901 normalized triples, 645 explicit unit exclusions, 2 classical retained and 254 nonunits. 53,213,990 heterogeneous search iterations (sum of individual search counters, not distinct inputs). 1290 unique direct/inverse normalized certificates, 15480 independent derivative evaluations (including rotated exponents), 9030 separation inverses, 3 independently irreducible field models. The independent full-bit coverage check finds all 647 unit orbits.

Complete local reproducibility archive cubic-ambient-485052-20261208.zip: SHA256 7bb0c9ea7c05ba49b1a40c31bd73519dc5530bfcdd897bf109aa84c8282ba457.
certificates.json SHA256 33733e56d6a0f99efb15f34644ee4f1220252c432aaf008dc3f2d93470f3dbae.
CubicAmbientOrbit485052.lean SHA256 d205aed0cc905c51bcf969a2e53d2bdad73e598249eef1efd0ab0f23d940d827.
RESULTS.json SHA256 155f6d870d5ff2ad999c3748a9c721cceee366f70317ebf0ebde149a0b33ab52.
The full candidate source and sample are NOT Lean compiled in this run. The local runtime has no Lean or network checkout; the priority exact finite theorem jobs are still queued. No official path, publication marker, upstream proof, or credit is claimed.