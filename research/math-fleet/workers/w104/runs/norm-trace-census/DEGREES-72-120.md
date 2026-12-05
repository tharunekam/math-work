# Complete unit-circle Frobenius classifications in dimensions 72 and 120

In GF(2⁷²) exactly one of the 26,121,388,032 permutation Frobenius orbits satisfying the outer unit-circle Frobenius condition has differential uniformity four. In GF(2¹²⁰) exactly one of the 406,467,072,000,000,000 such orbits qualifies. It is the inverse in each dimension. These are counts for the indicated unit-circle class. The unrestricted counts in dimensions 72 and 120 are separate problems.

Write the dimension as 6c, with c=12 or 20 respectively. Normalize the full exponent to one modulo 2^(3c)+1. This normalization is unique in each full Frobenius orbit. Indeed the order of two on that group is 6c, since 2^(3c) is minus one and no smaller positive exponent can give ±1 before 3c. CRT therefore gives exactly φ(2^(3c)−1) unit orbits with this outer condition.

A four-uniform permutation restricts to a four-uniform permutation on each even-degree subfield in question: the restriction inherits the upper bound and its four GF(4) inputs give the lower bound. The established finite classifications in dimensions 36 and 60 leave inversion, the Bracken–Leander exponent B=1+2^(3c/4)+2^(3c/2), and its compositional inverse as the only possible ground orbits. These classifications are the computational results in ../degree36/README.md and ../degree60/README.md on W104.

On the other hand, GF(2^(2c)) is also a subfield, and its only four-uniform permutation power orbit is the inverse. For c=12 this is the W23 degree-24 pinned Lean run 47338355337, also used explicitly in the W104 degree-48 proof. For c=20 it is the complete, independently replayed degree-40 census in ../quadratic-census/FINITE-REPLAY.json. Since 2^c+1 divides 2^(3c)+1, the normalized exponent remains one on the smaller unit circle. The unique choice in the smaller inverse orbit is consequently −2^c modulo 2^(2c)−1, which is minus one on GF(2^c)*.

The Bracken–Leander ground candidate, restricted to GF(2^c)*, has residue 577 for c=12 and 33793 for c=20. Neither is any rotation of minus one on that group. The same holds for their inverse residues since inversion preserves the full inverse Frobenius orbit. Therefore the actual ground restriction in dimension 3c must be −2^k for 0≤k<3c. Its smaller restriction is minus one, so c divides k. This leaves exactly k=0,c,2c. The last two exponents are exactly the pair excluded in ALL-SEXTIC.md under runs/norm-trace-census/sextic, with Q=2^c. For k=0 the CRT residues are −1 and +1 in the quadratic extension and give −2^(3c), a rotation of inversion. Inversion is four-uniform in the even ambient fields.

The table and checker verify all projected residues, excluded inverse rotations, totient factors and candidate choices. The finite sources and the universal sextic theorem supply the field-theoretic premises.

    python3 check72_120.py
