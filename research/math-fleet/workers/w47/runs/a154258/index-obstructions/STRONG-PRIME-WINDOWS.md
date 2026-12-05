# Prime fractions exceeding 97 percent and 99 percent on full progression windows

Let L_k=φ^(2k)/5. Use the two arithmetic progressions n≡R (mod D) in `strong-prime-windows.json`, the even one first. For every sufficiently large k in the indicated scale progression, **each** n in the following real window on its indicated input progression satisfies the assertion about **every** A154258 witness:
 
| Input | Scale phase | Window for n/L_k | Necessary odd-prime summand |
| --- | --- | --- | --- |
| even | k≡1442 (mod 10080) | [1.597,1.598] | p>0.97n |
| odd | k≡3 (mod 1440) | [1.148,1.149] | p>0.99n |

Both unions of complete progression windows have positive lower asymptotic density. In each window a fixed admissible seed shift x supplies genuine witnesses for ≫L_k/log L_k of the inputs by the prime number theorem in the reduced residue class R−x modulo D. These are lower-density and witness-size results, not an all-input existence result.

## Exact arithmetic and guards

For fixed offsets i=s−2k,j=t−k the normalized shift differs from √5φⁱ+φ²ʲ by O(1/L_k), uniformly in all nonnegative s,t, by the elementary Binet formula. The exact verifier uses pairs of integers in Z[φ] and exact ordered-field signs. The even open band (.0477,1.599) and odd open band (.0113,1.151) contain all normalized shifts that could violate the two prime fractions on the stated windows, with fixed positive margins after applying the uniform error. Offsets below −21 are treated as a whole interval from zero to the corresponding next axis bound. Upper offsets need only i≤4 and j≤3. The verifier checks every one of the 1440 partner residues on every intersecting full row or column, with the registered parity condition. It then checks all finite pairs of offsets in the band.

The base progression for each parity is a CRT combination of nontrivial divisors of prime candidates. An additional modulus excludes equality with any original sieving divisor using *all* Fibonacci pairs modulo that modulus. Exact comparisons give 214 finite candidates on the even side, of which one needs further treatment, and 256 finite candidates on the odd side, all excluded at the base. In the even case the remaining offsets are (−8,−8). On k≡1442 (mod 10080), the shift F_(2k−8)+F_(k−8)² is 4 modulo 13 and 14 modulo 29. The two return periods are respectively 28 and 14. Impose these same two congruences on n. The residual is then divisible by both distinct primes, regardless of its size. The odd progression needs no further congruences.

The JSON includes the seed, every divisor/residue pair, exact base and refined CRT data, and all offset counts. The JavaScript verifier regenerates the counts and the refinement from these inputs and checks the reduced class of the seed. Its command is `node verify-strong-windows.mjs strong-prime-windows.json`. The lower-density assertion follows by comparing the latest completed window to each endpoint between consecutive geometrically spaced scales, as in FINITE-OFFSET-ELIMINATION.md.
