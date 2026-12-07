# The characteristic 107 and the entire 4 times a power of 5 family

Let T(P) be the exact Fibonacci state period at an odd prime P and put d(P)=T(P)/gcd(T(P),6). Call P regular if d(P) is 1, a power of two, an odd prime power, or twice an odd prime power. Each characteristic is assigned one arbitrary forbidden residue of the shift F_s+F_t².

**Theorem.** For each input parity and every finite regular background, the three further characteristics 107, P, Q cannot cover all admissible shifts if d(P)=4·5^j for some j≥1. The third characteristic Q and its forbidden residue are unrestricted. Covered or repeated regular characteristics can simply be omitted from the list of extra rows. The statement applies to actual indices s,t>1 by periodic lifting.

This excludes every minimal three-exception modular cover containing 107 and any member of an infinite family of normalized orders. In particular all arithmetic progressions whose odd prime divisors consist of regular primes, 107, one such P and at most one further exceptional prime contain infinitely many represented inputs. Take the escaping admissible shift against the progression, then apply Dirichlet to its reduced prime residual progression. If the progression has odd modulus, the parity can also be prescribed by subdividing it.

## Quinary loss on each binary label

Fix an admissible even-index phase s=2h+12i, t=2g+12l, with h,g modulo 6, and fix i,l modulo 2. The dyadic part of the order under the step 12 for P divides 2. Its other acting component has order 5^j. For fixed l, the ordinary Binet trace is A u+B/u as u ranges through the cyclic group of that odd order, with A,B nonzero. Any given shift value yields a nonzero quadratic equation in u and has at most two preimages. Thus on every fixed binary label P removes at most 2/5^j of the quinary coordinate for j≥2, in particular at most 2/25. The calculation takes place modulo P or in its quadratic field extension; P differs from 2 and 5 for these orders. Independence of the coordinate i modulo 5^j from the imposed binary digits follows by CRT.

At j=1 the complete normalized-order factorization is 41·2521. The case P=41 is the theorem at d817cf65a09d8a2c12055cf0ebd9affa6748a9ef. For 2521 the exact enumeration of the 25 quinary digits on every individual binary label has peak two for each parity. Hence the same 2/25 loss holds. All later bounds refer to an absolute deleted portion of the raw quinary coordinate.

The quinary regular survivors have measure strictly greater than 1/5 on each even-even phase, proved at f05d06167c06c4d887dfdf66abf45a2a7fd9d50d. Deducting 2/25 leaves strictly more than 3/25 on every label. In particular four different quinary first-digit pairs still have positive mass. Their identity can depend on the phase and the two binary digits. Once the label is fixed they are independent of all additional binary digits and of the ternary choice. The independence follows because the complete quinary restriction of P on this grid depends on the binary coordinate only modulo 2.

## Transfer of the higher-order exclusions

Use the 41/107 theorem at d817cf65 with a forbidden residue at 41 which never occurs on the relevant parity of the even-even grid. Such a residue exists for each parity, as direct enumeration gives five empty residues. The dyadic part of its good-label test involves 107 and the ternary survivors. Its quinary test passes on every label in this assignment. With P in place of this empty 41 stripe the quinary mass remains strictly greater than 2/25 everywhere, so every label previously certified as good remains available with the same ternary and binary data. For any use of the finite count m of eligible good labels, retain precisely the formerly certified label set. This preserves both sides of the comparison rather than increasing the upper-certificate count.

The ternary coordinate on a good label has mass greater than 1/9 outside 107 and the quinary coordinate has mass greater than 2/25 outside P. The reflected-intersection argument excludes 15|d(Q), and the independent primary fiber bounds exclude 9|d(Q) or 25|d(Q). The independent three-exception prime-support theorem already excludes all prime divisors exceeding 5 in an exceptional order. Therefore an exceptional third order must have the form 2^a q, q=3 or 5, a≥2. For a≥7 the two allowed binary image pairs per good label contradict the archived greater-than-1/128 mass. For a=5,6 use exactly the archived comparisons on the empty-41 label sets. The five previously refined a=5 cases all have a nonempty 41 stripe, so no changed label is required in this specialization. This leaves a=2,3,4.

For the three remaining ternary orders d(Q)=12,24,48, the earlier finite proof on the absent-41 assignment applies verbatim to the ternary and dyadic masks. Its quinary requirement is only one surviving first digit. This is available in all labels after P. In the remaining quinary orders the complete lists are d=20 with 41 and 2521, d=40 with 241,2161,20641, and d=80 with 1601,3041,23735900452321. If Q=41 the earlier result for 41 and 107 already allows an arbitrary third P. The primes 2521,20641 and 23735900452321 each hit at most two quinary digits on every binary subtype, which together with P consumes at most 4/25. Thus a quinary digit always survives these primes.

## The four remaining finite fields

For Q=241,2161,1601,3041 choose one fixed binary subtype on which the 107 row hits at most one ternary first digit and Q hits at most three quinary first digits. Ternary regular survival is greater than 1/9 and quinary regular survival exceeds 5/25, so 107 and the quinary pair P,Q both leave positive mass there. Their primary coordinates are independent at the chosen binary subtype. The other regular coordinates have their previously established positive masses.

For every residue at 107 discard the coarse labels where its exact ternary hit count reaches two. For every residue at Q discard the finer labels where its quinary count reaches four. The finite proof allows P an arbitrary conditional loss of 2/25 everywhere, so no residue data for P is needed. At each low signature σ modulo 3·7·23, subtract from the valid global lower bound on full dyadic survivor mass the raw mass of this discarded union which can pass the three specified low exclusions. This is an upper bound on discarded final survivors and uses no proportional localization of a global density. The global bounds are the 966 absolute bounds from the 95.4125% proof at 3b354a078ae85dec89d6446920ded7d0cb2c83ca.

| Q | Lowest remaining even binary mass, numerator over 2^60 | Lowest remaining odd binary mass, numerator over 2^60 |
|---:|---:|---:|
| 241 | 63565371921870083 | 45781321098407171 |
| 2161 | 55684072573971715 | 20167098217737475 |
| 1601 | 81579770431352067 | 45781321098407171 |
| 3041 | 81579770431352067 | 45781321098407171 |

Every entry is strictly positive. These four fields exhaust the remaining cases.

Run `node verify.mjs > readback.json` and compare it with `results.json` byte for byte. The executable reconstitutes the 107 and all quinary subtype masks directly from Fibonacci recurrence, merges identical discarded sets, and inspects all 483 fixed low signatures for each set. The companion input retains the 966 inherited dyadic prefix counts and both base numerators from the immutable parent archive. This manuscript is a mathematical reduction with an exact finite arithmetic replay. Its upstream A154258 prime-existence theorem remains open.
