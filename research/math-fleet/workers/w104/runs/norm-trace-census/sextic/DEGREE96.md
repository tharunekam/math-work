# Exactly one unit-circle Frobenius orbit in dimension 96

For q=2^48 consider all permutation exponents modulo q²−1 whose residues modulo q+1 are Frobenius powers. Exactly the inverse orbit has differential uniformity four. This covers φ(2^48−1)=109,586,090,557,440 Frobenius orbits. The factorization uses the distinct primes 3, 5, 7, 13, 17, 97, 241, 257, 673 with 3 occurring twice.

The degree-48 base census and the quadratic norm-ratio argument in ../DYADIC-TOWER.md allow exactly three classes. Normalize the exponent to one modulo q+1. Its residue on the ground multiplicative group must be −2^k with k=0,16,32. The class k=0 is inverse followed by Frobenius. The stand-alone binary-field packet gives six increment-one inputs at each of the other two exponents, in dimension 96 itself. The two exponents are multiplicative inverses modulo 2^96−1. Both six-point fibres are independently evaluated.

The polynomial of degree 96 encoded in degree96-binary.json supplies the modulus over GF(2), with bit i the coefficient of X^i. The checker uses Rabin's irreducibility criterion, verifies the CRT projections, re-evaluates each monomial by binary long multiplication and polynomial division, and checks both inverse orientations. Run:

    python3 verify_binary.py degree96-binary.json

The construction starts over GF(65536) with a cubic Kummer generator and a quadratic Artin–Schreier generator. A separate change of basis produced this binary polynomial packet. These numerical certificates concern the outer-unit-circle subfamily. The unrestricted degree-96 count remains open.
