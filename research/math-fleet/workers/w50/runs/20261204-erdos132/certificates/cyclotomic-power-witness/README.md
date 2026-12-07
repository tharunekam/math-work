# Cyclotomic power witnesses for physical root polygons

`CyclotomicPowerWitness.lean` proves the existence of a rational cyclotomic field automorphism acting by x ↦ x^e on every n-th root when gcd(e,n)=1. The physical version fixes the concrete intermediate field Q(ζ) inside C, with a supplied primitive physical generator. The file also constructs the embedding of the abstract cyclotomic field that sends its distinguished root to that prescribed ζ. The simultaneous exponent-two trace formula uses only field operations.

`CyclotomicTripling.lean` derives a six-old-site bound for a nonzero, nonunit Laurent observer at any order coprime to three, in particular at order fourteen. Its degree-six eliminant has coefficient 3ab² at degree five. The parent W50 work supplies the separate exponent-two quartic and the complex-distance adapter. The input field of the six-site bound is the physical cyclotomic intermediate field.

The mathematical application to regular fourteen-site cores and its exact finite computations are recorded in the adjacent regular-fourteen-core-29-30 directory. The stock kernel status and source hashes belong to individual checker receipts.
