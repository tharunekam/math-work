# Complete seventh-power diagonal covers

For m=x⁷, the diagonal k=t+a, l=t+b has terms 1+c·x⁷·6^t with c=2^a3^b. Each JSON certificate prescribes one CRT progression for the seventh root x and lists local rows [r,n,d,y]. The row requires x≡y modulo d, 6^n≡1 modulo d and c·y⁷·6^r≡−1 modulo d. It therefore supplies a divisor for every t≡r modulo n. The older rows use the inherited root class. Each listed divisor is greater than one and strictly smaller than the actual seventh-power multiplier for every x=root+j·modulus with j≥0.

| Input | New coefficient and diagonal | Prior class | Period | Old rows | New moduli | Modulus digits |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `fifth-diagonal.json` | 4, k=l+2 | Four diagonals plus 23,47 | 166320 | 7 | 120 | 980 |
| `sixth-diagonal.json` | 16, k=l+4 | Canonical fifth | 720720 | 30 | 70 | 1932 |
| `difference-minus-three.json` | 27, l=k+3 | Canonical fifth | 3603600 | 19 | 288 | 7546 |
| `combined-plus-four.json` | 16, k=l+4 | Coefficient-27 refinement | 17907120 | 33 | 209 | 11666 |

The last row combines both new directions into one progression for the root x. It certifies every difference from −3 through +4 at the same time. The search froze a near-cover of period 942480, then lifted its 314 initially missed classes by a factor of 19. Final verification checks the entire resulting period and the global seventh root.

The fifth class certifies all |k−l|≤2 and the full k−l≡3 (mod 4) set. Its coefficient-16 refinement covers every difference from −2 to +4. The separate coefficient-27 refinement covers every difference from −3 to +3. These last two rows are siblings with different root progressions. All preserve the seventh-power subgrid and any previously established proper-divisor condition on the indicated parent. The full Erdős 203 root still quantifies over every pair of natural exponents.

Run `node check_diagonal_certificate.cjs fifth-diagonal.json`, or substitute either other JSON filename, in this directory. The checker independently recomputes the global root and multiplier congruences, all local modular identities, pairwise coprimality against the cumulative CRT modulus, strict properness and every exponent class. Each corresponding results JSON contains the multiplicity histogram. Primality of auxiliary divisors is unnecessary.

The 166320-period system also has [a separately kernel-verified Lean proof](https://github.com/tharunekam/math-work/tree/dff7f8422ab4fc4f7ac5ddfc242e7cfd30184070/research/math-fleet/workers/w9061574/research/fifth-cover). The coefficient-16 and coefficient-27 arithmetic checks here are independent finite verifications. Candidate divisors for the search came from integer factorization of cyclotomic values Φ_n(6), the [Cunningham Project factor tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt) and direct prime sieves. The checker relies only on the integers given in each certificate.
