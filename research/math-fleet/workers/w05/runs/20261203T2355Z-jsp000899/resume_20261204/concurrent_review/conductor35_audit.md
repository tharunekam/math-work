# Independent audit of the two conductor-35 families

I checked the full all-cardinality statement in global_forcing/conductor35.md at SHA-256 `53ec030436b09e8663cc0e646efb4e572c9388e9a16a039ab1822e62693805ec`. It passes for units of each field Q(zeta_(5·7^a)) and Q(zeta_(7·5^a)), for all a≥1.

| Source in global_forcing | SHA-256 |
| --- | --- |
| conductor35_residue.py | 52666c460d00f44d77ff5fc3fbf2d1ef943621f083fc1db01ce1dedd6c37b6a6 |
| conductor35_residue.json | 5cb3fa3573437f16cb2c980f8df9b7a78f8b757be75e831e2b261fa053db2d66 |
| conductor35_p5.json | 1f055c114d7e83e818ef6045421589a75e5b0acabc613cf25a39581a7b7eb3e5 |
| verify_conductor35.py | ceb721e61970efbf5e65d541097e716b760bd998184e49b1129a9fc613c8ba3a |

In either characteristic p the primitive root of order ell·p^a can be sent to a primitive ell-root. The reduction of its cyclotomic polynomial is a positive power of the ellth polynomial by the indicated quotient identity and Frobenius. The residual degree is the order of p modulo ell, namely four for 7 modulo 5 and six for 5 modulo 7. The residual involution on the image of the cyclotomic ring is raising to q=49 or 125: on the generator this gives its inverse, since q≡−1 modulo ell. This verification uses ring maps on the chosen generator and therefore applies to all integral sites. A difference and its inverse are integral, ensuring a nonzero reduction and distinct coordinates. As the unit's doubled direction is a root of order dividing 2ell·p^a, the nonzero residue difference d must have d^((q−1)2ell)=1. This reduction is uniform in the ramification exponent a; the p-primary roots have trivial reduction for every exponent.

I verified both raw partitions in presentations independent of the published moduli and their multiplication routines. In characteristic seven I used the fifth cyclotomic polynomial to construct the field of 2401 elements; in characteristic five I used the seventh cyclotomic polynomial to construct the field of 15625 elements. These polynomials are irreducible by the multiplicative orders computed above. In each alternate field I found a root of the source modulus, transported every base-p encoded residue using its polynomial evaluation there, and checked the resulting map was a bijection. This independently also proves the source moduli irreducible. A full cyclic multiplicative group table gives the allowed difference as the fifth-power subgroup of order 480 or the ninth-power subgroup of order 1736. The subfield is the unique subgroup of order q−1 with zero adjoined.

In characteristic seven there are exactly 119 extensions of the normalized pair and 72 outside the 49-element field. The 72 rows list every third point exactly once. Their partitions exhaust the independent common-neighbor sets, with no adjacency within a part; 60 rows have eight parts and 12 have nine. In characteristic five there are 279 pair extensions and 156 outside the 125-element field. All 156 rows were independently verified in the same sense; 146 have twelve parts and ten have thirteen. A clique through a non-subfield third point has size at most three plus the number of parts, giving 12 and 16 respectively.

| Independent verifier and output in concurrent_review | SHA-256 |
| --- | --- |
| verify_conductor35.py | 0d37e4135a78138260494b367a9703d01fd592dd677d124128c5f48f8d320cac |
| verify_conductor35.txt | 8c7d2e7d184757e63ea98401e7a1ff012d801be7d6b0be5df4c61210c574c487 |
| verify_conductor35_at_five.py | c7a183a8f3be9681bb828559b72c1e96897780bd0600448c472a141a5ae933bd |
| verify_conductor35_at_five.txt | b751da4f97ef0f8d218d072b5b71bc2730494792e0f290a9e805c5ff1a9bb49b |

Thus when n≥18 the entire normalized residue configuration is in the indicated q-element subfield. Its differences then have identity doubled direction under residue conjugation. The 2ell component of every original doubled direction is trivial by separable reduction of the 2ell-th roots of unity. Two normalized anchor directions determine each genuine site in the pure p-power cyclotomic field, with inverses of its nonzero differences remaining integral. Equal-spoke unit ratios in this smaller field have at most two possible representatives at any single radius by the established prime-power lemma. The global half bound follows for n≥18, and the known unrestricted finite result covers n≤17. This argument does not cover arbitrary simultaneous powers of both odd primes, nor arbitrary algebraic or real configurations.
