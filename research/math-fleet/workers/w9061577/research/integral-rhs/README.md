# Integral-abscissa bounds and fixed quartic right-hand sides

The eight signed pair sums in the adjoining table retain one selected PARI quartic class each after the prior local tests. The original output is in `verification/signed-pairs-65-256/selmer-and-good/covers/` at commit `bcb2c86b84239e6be0f3a22fdc66aaae710afc09`. Run `node research/integral-rhs/verify.mjs --check-origin` from the worker root. The optional origin check requires the exact quartic and the exact abscissa numerator to occur together in the native PARI transcript, independent of the original 2-Selmer class number. The result must equal `receipt.json`.

The homogeneous quartic cover has y²=F(s,t) and has abscissa X=G(s,t)/(B F(s,t)) on the fixed elliptic curve. A rational projective parameter can be normalized to relatively prime integers s,t. For an integral X the square h=F(s,t) divides G(s,t). The script takes both affine charts. For each it solves the degree≤3 polynomial Bézout system for the two quartics, using fraction-free determinants, and checks all eight integer coefficient identities after clearing denominators. Homogenizing the identity in one chart proves that h divides the computed denominator times a seventh power of one parameter. The other chart gives the analogous formula for the other parameter. Since the parameters are coprime, h divides the least common multiple D of the two denominators. Direct trial division certifies the primes in each factorization of D. Thus the positive square divisors of D exhaust the possible h. The pole F=0 maps to the point at infinity and gives no integral affine source.

To eliminate a stated h at p, enumerate both nonoverlapping primitive projective charts. The necessary condition on a chart is that its F-value equals h times the fourth power of a p-adic unit. At an input disk x+rZ_p, evaluate the quartic exactly at its integer center, and use its four Taylor coefficients to bound the precision of its value throughout the disk. Reject the disk when its valuation or unit residue contradicts h. For odd p, fourth-unit tests use p; for p=2 they use 16. Each subdivision partitions the entire disk. The code treats any unresolved depth-limited branch as open. Every reported exclusion exhausted all its branches.

| Signed j | Square divisors of D | Retained right-hand sides |
|---|---:|---|
| −129 | 24 | 7396 |
| −144 | 24 | none |
| −194 | 18 | 9409 |
| −89 | 36 | 71289 |
| 152 | 36 | 3249 |
| 206 | 54 | 9, 169 |
| 227 | 24 | 51529, 206116 |
| 72 | 16 | 9 |

For −144 an ordinary modular enumeration also suffices without any Taylor subdivision. All right-hand sides divisible by 16 are excluded modulo 8, the values 1 and 81 modulo 16, 36 and 2916 modulo 64, 4 and 9 modulo 5, and 324 and 729 modulo 27. Each test excludes the quartic equality on primitive residues alone. Together with the previously excluded neutral class, this rules out the entire signed fixed-sum fiber −144. For other rows, retained means that no exclusion was used for that right-hand side in this table.
