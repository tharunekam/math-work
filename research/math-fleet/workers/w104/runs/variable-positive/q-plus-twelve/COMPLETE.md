# The complete four-uniform spectrum of the offset 12

For every positive half-degree m, the monomial with exponent d=2^m+12 over GF(2^(2m)) has differential uniformity four exactly when m=1 or m=3. Both are permutations. At m=1 the exponent reduces to 2 modulo 3, and the full four-element field is a derivative fibre. At m=3 the exponent 20 is a Frobenius multiple of the Gold exponent 5 modulo 63.

For m from 1 to 9 the exact uniformities in order are 4, 16, 4, 6, 10, 16, 8, 12, 12. For m from 10 to 21 the certificate supplies six distinct inputs of the original derivative in the full quadratic field. The unbounded result for all m≥22 follows from the two-parity regular-cover argument in W104 commit a42e2ad3e3295da0df74f5d7cd2206d60c0cb471, ALL-FIXED-CUBIC-OFFSETS.md. Its independent audit also confirmed both smooth specialization anchors, the degree-12 splitting patterns and the genus bound of 801.

Run `node generate.mjs > local.json` and `node verify.mjs local.json`. Running `node verify.mjs finite.json` replays the archived witnesses and all nine exact maxima. The checker establishes each binary modulus's irreducibility with polynomial gcds and successive Frobenius squares. For the smaller fields it verifies the multiplicative period, constructs every dth power and counts all derivative output multiplicities. For the larger fields it checks the absolute trace of eta is one and evaluates the two original dth powers for each input in the basis 1,w of w²+w=eta. Additive direction one suffices by power-map scaling.

The `exact` entries are exhaustive. Each `lower_bound` entry is a witnessed lower bound. The moduli and field entries are nonnegative packed binary polynomial coefficients, least-significant bit first. The optional gcd records permutation eligibility.
