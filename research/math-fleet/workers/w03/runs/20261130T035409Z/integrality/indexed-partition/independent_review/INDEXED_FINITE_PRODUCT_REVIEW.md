# Independent review: indexed contributions and finite polynomial parity

## Verdict

**PASS for ordinary mathematical correctness, exact statements, and static source preparation.** The three new declarations remove the positive-multiplicity restriction without losing indexed repeated weights and then prove parity of an explicit finite polynomial coefficient sum. The coefficient expansion is supplied by the separately reviewed algebraic proof; it is not assumed in the endpoint.

This reviewer did not implement or edit these tails or guards. No Lean compiler was invoked during this review. The proposed combined check has five selected declarations, including the two coefficient-expansion declarations, and requires five original-type guard checks and ten complete allowed-axiom reports. Final assembled bytes and any new runtime profile must be bound separately before execution.

## Exact reviewed packet

| File | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| `IndexedPartitionTail.lean` | 4739 | `28e485987c6e2d0d189f5740575bbf466833de4a0527add62c008f10851850c2` | `089ff1cc5a003895d2d8aeb5c9ecc363fbdbc633` |
| `IndexedPartitionGuard.lean` | 930 | `69eb800f139b3ac5aba52643762bd275c8fe2f54f52af632f7e49d1d107197f4` | `2a5c6f204259a816d911198ebbbcf5bb978291b8` |
| `FiniteProductParityTail.lean` | 2542 | `7e527261836fe1c377a10679126f5e6bd4d4ccd869172907b63936a1515570f2` | `b5032ecf1f307775f2bcbfb6c3e8c83b7685461a` |
| `FiniteProductParityGuard.lean` | 964 | `f57242f4a0e0c4fea61ba7fb11ea60d5a27256b3cb71ad35c4e3f2253de010b4` | `b103b7ee6bb8858fc66a1842e36aa6be91da5c3b` |

The manifest SHA256 is `1535b170dc0931f7b61c41b13e5afdb646beba8cc206ad348db3a73c23059c46`. All five listed packet files, including `INTERFACE.md`, and all three declared dependency files were independently compared to their byte counts, SHA256 hashes, and Git blob identities.

The complete accepted partition dependency is SHA256 `572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c`, at same-repository commit `b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9`. Its actual run `46356228050` has a separate independent receipt review. The finite coefficient source is SHA256 `8a0d98caa319d800bee602e2ce979f762e847bffcd77aa7732a2776e3bca0760` and its guard is `6e10ca2be30cc4b2cec6f982a12d5ca5d5be09783528e536996413806dab63d8`; those remain ordinary-proof reviewed and await compilation in the new composition.

## Removing inactive multiplicities

For any finite indexed set `J`, arbitrary integer exponent vector `nu`, and natural multiplicity vector `m`, an omitted index has `m(i)=0`. The existing coefficient table gives `factorCoeff(z,0)=1` for every integer `z`. Thus deleting the index changes neither the product for `nu` nor the product for `-nu`.

The proof applies the subset-product identity to each product and then unfolds the fixed symmetrized-contribution definition. Its equality is valid without positive weights, injectivity, nonemptiness, or a Möbius range restriction on `nu`. When all multiplicities vanish, both products are one and both sides equal two. The guard repeats the exact filter and the existing fixed contribution definition.

## Indexed weighted divisor parity

Let `K` be the indices with positive multiplicity. The zero terms outside `K` do not change the mass `sum w(i)*m(i)=n`. On `K`, both weights and multiplicities are positive. The missing-prime theorem therefore applies to the indexed family `w(i)*m(i)` and supplies an odd prime at most `n` avoiding every such product. It avoids each active weight in particular, and the prime-coverage hypothesis gives divisibility into `M`.

The active set is nonempty because its mass is at least five. An active index supplies a positive multiplicity, so prime-square vanishing of its extended Möbius exponent makes the fixed contribution zero. On prime-free divisors, all active exponents reverse sign together, and the two products exchange places. The accepted weighted-divisor parity theorem then applies. The filter identity transports its result back to the full indexed set.

All quantifiers are retained: the type is arbitrary, `J` is finite, weights are positive on `J`, multiplicities may be zero, and only the weighted total is constrained to `n>=5`. Distinct indices may carry the same weight. No image or quotient of the weight map is used, so no injectivity premise or merging of distinct factors is hidden. The modulus is any positive natural satisfying the stated odd-prime coverage. The natural quotient `M/d` is explicitly cast to the integers after division.

## Exact finite polynomial coefficient parity

The final declaration uses the actual two products indexed by `Fin n`, with weight `i+1` and multiplicity choices `Fin(n+1)`. The two coefficient tables use the positive and negative extended Möbius exponents. Its conclusion is evenness of the weighted divisor sum of the degree-`n` coefficient of the sum of those two integer polynomials.

The separately proved coefficient identity expands each weighted coefficient into the finite function grid `Fin n -> Fin(n+1)`. The local function `F(d,m)` includes the exact degree test. If the test fails, its divisor sum is zero. If it holds, the indexed parity theorem applies to the strictly positive weights `i+1` and the natural-valued multiplicities from the finite choices. The unchanged w07 `two_dvd_sum_of_partition_expansion` then interchanges the two finite sums and combines the termwise divisibility. The conversion between evenness and divisibility by two is over the integers.

The explicit final guard reproduces both polynomial products, both coefficient tables, both signs, all monomial degrees, the degree-`n` coefficient, the weighted divisor sum, and every hypothesis. It expands each Möbius conditional literally. It neither assumes a cyclotomic coefficient identity nor replaces the intended coefficient with an abstract contribution.

## Static checks and remaining boundary

The tails introduce only the three declared theorems, ordinary finite-set manipulations, and reuse of accepted arithmetic interfaces. No new axiom, placeholder proof, evaluation command, unsafe definition, syntax override, or option override was found. The finite-sum closure's actual pinned statement was read and matches the supplied expansion and per-tuple divisibility arguments. No additional computational scan was needed to assess this finite algebraic proof.

The prescribed assembly order is coherent: the complete accepted partition source, the exact coefficient source with only its initial duplicate import removed, the indexed tail, and the finite product tail. The original guard order is the two coefficient guards followed by the two indexed guards and the final polynomial guard. This review approves these component identities and mathematics; it does not claim that an as-yet-unbound assembled file has been compiled.

The endpoint is parity for explicit finite integer polynomials. Identifying their low coefficients with the cyclotomic pair, handling the auxiliary prime above the degree, the small-degree cases, and final target normalization remain separate. Nonnegativity also remains separate. No full catalog result or novelty claim is made, and no remote writes were performed by the reviewer.
