# Cubic ambient degrees 42, 44, 46: exact restricted exclusions and affine trace solver

Scope: binary weight-three permutation powers in even dimension only. This is a continuation of W23/W104 work, not a proof of the unrestricted H4 upper bound or a new registered solution. The last degree-46 exponent has a prior W104 certificate in the finished degree-46 census (slice 15); the new construction independently confirms it in a different polynomial field model.

## Algebraic reduction

Let K=GF(2^{2m}), F=GF(2^m), q=2^m, A=2^a, B=2^b and d=1+A+B. With D(x)=(x+1)^d+x^d, expansion gives
D(x)=1+x+x^A+x^B+xx^A+xx^B+x^Ax^B.
D(x+1)=D(x), and D(x^{2^j})=D(x)^{2^j}. Thus each of three distinct classes modulo x~x+1 with equal D gives six distinct inputs. Normalizing outputs by Frobenius is legitimate only when applying the same rotation to inputs and deduplicating translation classes.

For unit weight-three exponents, the three binary positions have one parity represented once and the other twice (all same parity would give d divisible by 3). Rotate the singleton position to zero, giving unique odd a,b with 0<a<b<2m. The previous reciprocal torsion theorem excludes gcd(d-2,2^{2m}-1)>3. Its explicit six inputs were independently evaluated for every excluded exponent.

### Affine trace equation, arbitrary cubic shifts

Write Tr(x)=x+x^q. Fix c in F and x0 with Tr(x0)=c. For u in F,
D(x0+u)+D(x0)=D(u)+D(0)+P(x0,u),
where P(x,u)=(x^A+x^B)u+(x+x^B)u^A+(x+x^A)u^B.
Because D(u)+D(0) belongs to F, its relative trace is zero. Hence
Tr(D(x0+u))=Tr(D(x0))+(c^A+c^B)u+(c+c^B)u^A+(c+c^A)u^B.
The second term is F2-linear in u. Consequently every fixed input-trace/output-trace slice is either empty or an affine binary subspace of the m-dimensional ground field, exactly the solution set of an m-column binary linear system. This holds for all cubic shifts and does not require the norm-pair condition.

For c=0 and c=1 all derivatives belong to F: x^q=x or x+1 and D is invariant under +1. Searching these two cosets together yields many explicit six-input obstructions not seen from the ground alone. For the final degree-46 residual, solving the trace equation at output trace 1 instead of 0 produces a six-input witness after 23849 sampled trace values (5254 soluble, 23965 enumerated solutions before the hit). This is an exact witness, not an exhaustive claim about other traces. The prior slice-15 certificate is at 78f8ce8c8a33e3c1cbe42c60371ee1c825a9cf13, runs/degree46-finished/cubic-imaginary-15.csv.

### Norm-pair affine derivative equation

For d'=1+q+2^k, write C=2^k and N(x)=x x^q. Then
D'(x)=N(x)+(c+1)(x+1)^C, c=Tr(x).
For u in F, D'(x+u)+D'(x)=u^2+cu+(c+1)u^C=:L_c(u). Also Tr(D'(x))=(c+1)c^C.
These identities follow by expanding N(x+u)=N(x)+cu+u^2. When two binary positions differ by m, the original cubic exponent is a Frobenius rotation of d'; equal fibres are preserved by the output Frobenius map.

If u^C != u, c=(u^2+u^C)/(u+u^C) gives a direction in ker L_c. Two distinct nonzero directions modulo the line F2*1 force dimension >=3, hence >=8 same-output inputs. Alternatively, for trace values c_i with equal (c_i+1)c_i^C, the original derivative images of the cosets are affine spaces with column maps obtained by evaluating the derivative at a base point and basis shifts. Solve D_i(x_i)=D_j(x_j) simultaneously by binary elimination; each matched coset contributes exactly the size of its individual kernel. Disjoint cosets cannot share input points. Two or three matching cosets contributing >=6 distinct points suffice. No assumption that all trace-coset images intersect is used.

## Exact coverage and independent replay

The complete restricted census has 694 normalized triples, 120 nonunits, 571 explicitly excluded units, and 3 classical survivors (known mathematical theorems, not newly kernel verified). The counts by degree are:
| n | nonunits | torsion exclusions | physical search exclusions | classical |
|---|---:|---:|---:|---:|
|42|49|75|85|1|
|44|65|60|105|1|
|46|6|6|240|1|

The classical least representatives are 13, 4196353, 13 respectively. The classical positive classification uses established Kasami and Bracken–Leander results and a separate enumeration of their rotation/inverse weight-three representatives; it is not inferred from absence of a search hit.

Every one of the 571 excluded unit triples has direct and inverse rotation certificates, 1142 unique certificates total, independently replayed in polynomial fields using carryless Python multiplication and ordinary powering. Three irreducibility checks by Frobenius and prime-divisor polynomial gcd, 13704 derivative evaluations including rotated exponents, and 7994 separation inverses passed. Inversion transfer: if f is a permutation, f(x+1)=f(x)+b with b nonzero; for inverse power g and y=f(x)/b, g(y+1)+g(y)=g(1/b). Thus six distinct inputs transfer, then rotating the exponent rotates outputs. No unverified negative inference is taken from bounded search failures.

Search iterations/probes (heterogeneous, not unique field inputs): 61774089. Full replay includes all earlier ground and norm searches, the trace-one cross-coset search, GF(2^14) descent for n=42, and the nonzero trace affine solver for n=46. The attempted ambient and zero trace searches had no positive result; these are retained solely for reproducibility. Prior degree-46 result remains intact.

Certificate SHA256 6a1bc6db7096e00c04c177d7e098961a678a8d058029a6e05962ddc799e18793.
Full Lean candidate SHA256 dcd11947e6323d8422479d1fb6669a7be45b2393d8785a2e53d7f81d67e46aa9.
Results SHA256 45abc1c6ef8a40ad369bd1ad566ebef58e3dae6d3e8b3a8024fd30b02cc7bd44.

All new Lean candidates are uncompiled; samples staged separately. Keep priority canonical joins and exact parent verification ahead of auxiliary work. No official filing or new upstream credit. Universal root open.
