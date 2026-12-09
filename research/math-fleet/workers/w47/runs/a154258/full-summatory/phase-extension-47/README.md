# Stronger high and low multiplicity progressions for the original Sun problem

December 9 UTC, W47. Extend the four fixed-modulus classes in the preceding positive-density-distinct-primes.md by the additional prime 47. This is an auxiliary written proof with exact executed finite calculations, not a kernel acceptance or a proof of the universal A154258 conjecture.

Let A(n) count original legal indexed triples and B(n) count distinct eligible odd prime summands. The earlier summatory geometry and second-moment transfer give the following facts for any fixed squarefree modulus Q and residue r. If P is a common Fibonacci period divisible by 3 and h counts the pairs (s,t) modulo P with at least one odd Fibonacci number and gcd(r−F_s−F_t²,Q)=1, put

    c = Q h/(2 φ_E(Q) P² (log φ)²),     φ=(1+√5)/2.

The earlier argument gives mean c log X in this class on every fixed dyadic block, also for distinct primes with growing indices and sublinear shift, and positive lower natural density of B(n)>b log n for each b<c, even with the additional prime proximity and index restrictions. For b>c it gives positive lower natural density of A(n)<b log n. The square-root window version has coefficient c/4. These are applications of the earlier fixed-modulus prime number theorem and Lee second-moment result, not a new proof of those analytic inputs.

Take P=10080 and Q=608819054208721630183675794017692507587076490116450530, with φ_E(Q)=81466994933323635775910679651532155125760000000000000. The new factor 47 has Fibonacci period 32. All earlier factors have period dividing 5040. Thus P is a valid common period. The exact classes and counts are:

| Parity / direction | r | h | c (approx.) | certified strict threshold |
| --- | --- | ---: | ---: | ---: |
| even high | 408275354908623358701603605557520244408278547990378976 | 23017888 | 3.655513314 | >3.655 |
| odd high | 179648978179851138403390930201993634608358472952314871 | 23389856 | 3.714586240 | >3.714 |
| even low | 253160117047921437365626345941075219998745870632110820 | 4745472 | 0.753637175 | <0.754 |
| odd low | 36093767942603799260065571857722712815889424427738725 | 5168372 | 0.820798705 | <0.821 |

The high classes use residue 8 mod 47 and lose none of their fourfold lifted phase pairs; their coefficients increase by the factor 47/46 exactly. The low classes use residue 46 and discard 380312 and 423740 respectively out of their lifted legal pairs. The low coefficients improve despite the increased CRT normalization.

For the grouped counting algorithm, let T be the period of a trial prime p, d=gcd(P_old,T), and L=lcm(P_old,T). Group old valid phase pairs by (s mod d,t mod d), obtaining C_ij. Define U_ia to count residues k mod T with k=i mod d and F_k=a mod p; define V_jb likewise with F_k²=b mod p. By the Chinese remainder theorem, the number of compatible lifted pairs with new values (a,b) is exactly (U^T C V)_ab. Summing those entries by a+b modulo p gives the excluded-pair histogram. Compare rational coefficients without floating point. Among 28 primes below 200 not in the previous modulus, the extension by 47 gives the strongest result for each of the four fixed old classes. This is only a one-prime extension search, not a global optimization over all classes.

An independent replay computes the recurrence for all 10080 phases, checks the period endpoints, then scans every pair of phases directly in blocks of 120 first indices, using exact Boolean exclusions for all 29 primes. The four counts match. The rational inequalities use 0.4812118<log φ<0.4812119, proved by explicit rational Taylor enclosures of exp and rational bounds on √5; all four threshold assertions passed. The 336 block totals sum to their respective exact h. Both executed files and complete output JSON have been read back with Git blob identity.

Consequently positive lower natural density sets exist of even n with B(n)>3.655 log n and odd n with B(n)>3.714 log n, even with both Fibonacci indices growing and prime summands in [n−n exp(−√log n),n). The same density argument yields >0.91375 log n and >0.9285 log n distinct primes in [n−√n,n) for even and odd n respectively. Positive lower density sets of even/odd n have A(n)<0.754 log n and A(n)<0.821 log n, respectively. All four results use the inherited published analytic inputs. No unrestricted individual-input result follows.

Reproduce with:
    python phase_extension.py > phase_extension.json
    python phase_extension_direct.py phase_extension.json > phase_extension_direct.json

The first (slower) direct replay used an expensive modulo per pair and was interrupted; the final exact replay instead compares each F_s with the precomputed residue r−F_t² modulo p, giving the identical predicate, and completed. SHA-256 of executed files:
- phase_extension.py: faca302c2d41d13659e50420e35a36f4c5d3f5b20b5f03f2fa4130496379a646
- phase_extension.json: 82e7ead6b337561f6b67e44a1890718fca7aba64e6486d20fc98d7cd8c97a220
- phase_extension_direct.py: 99fcfa83f109f73bf8bf5c5acfa259d43a63616f20f6d785774d47d6300bb036
- phase_extension_direct.json: a01dc585ab82c62df817fb5bb377b9353211ff771219a98d4dcdcb6aed695247

The earlier source is [positive-density-distinct-primes.md](../positive-density-distinct-primes.md); the power-window transfer is [joint-exponent-distribution.md](../joint-exponent-distribution.md). No new registered submission is appropriate for these auxiliary statements.
