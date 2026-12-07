# Distinguished 17, degree four, exponent prime dividing the attaining index

Isolated W13 delegated support, reservation 0879f6b510774d945f4a1595659bb1f703dfe983. The registered principal owner remains W49 generation 4. No claim transfer or release, no root submission. Public catalog still lists the whole root open. This result complements q17-cofactor/README.md, which handled l not dividing r.

## 1. Exact single-parameter classification

Let l>17 be prime, tau(r)=2*l^4, n+2=r+2*l^4, 360360|n, and let the unique odd-exponent prime in r be 17. Assume l|r. The previous degree restriction proves 2,3,5|r. In the divisor product, each nondistinguished prime has exponent l^h-1 with h>=1, the distinguished prime has exponent 2*l^h-1 with h>=0, and the total h is 4. The distinct nondistinguished primes 2,3,5,l exhaust that degree. Consequently the only possible form, and conversely an exact divisor count for every prime l>17, is

    r = 17*(30*l)^(l-1),  n = r+2*l^4-2.

The wheel condition is equivalent to the simultaneous congruences

    l=3 mod4; l=8 mod9; l=1 mod5;
    l=2 or 5 mod7; l=5 or 6 mod11; l=2 or 11 mod13.

Here is the exact argument. Because r is divisible by 9, l^4=1 mod9 implies l=1 or 8 mod9. If l=1 mod3, l-1 is a multiple of six, so r=17=3 mod7; the wheel then requires l^4=3 mod7, impossible for a unit. Thus l=8 mod9, l-1=4 mod6, and r=17*(2*l)^4=6*l^4 mod7. The wheel equation reduces to l^4=2 mod7, i.e. l=2 or 5. Modulo 11, write a=l mod5 and b=l mod11. The even exponent e=(l-1) mod10 for a=1,2,3,4 is respectively 0,6,2,8. The finite unit table for 17*(30*b)^e+2*b^4=2 mod11 has solutions only at e=0, b=5 or 6. Thus l=1 mod5. Modulo 13, since l=2 mod3 the possible exponents e=(l-1) mod12 are 4 or 10; the analogous unit table has no solution for e=4, and b=2 or 11 for e=10. This forces l=3 mod4. Conversely all displayed congruences give the wheel by these same tables and the automatic conditions modulo 5 and 8. There are exactly 2*2*2*2=16 unit classes modulo W=360360 (two lifts mod8). Both implementations enumerate every one of the 69,120 wheel units and recover precisely these 16 classes. In particular l>=14471. Also l=11 mod60, so l-1=10 mod30. Because l is odd, l^4=1 mod16, and r is divisible by 32; hence 32|n, a stronger 2-adic constraint than W.

## 2. Actual successor exclusions and cofactor ties

Assume Good(n): tau(n-j)<=j+2 for all 0<j<n. For every allowed l, r>=17*570^18>10^10, so all fixed divisor-pair size inequalities below hold. The prior checked mod17 theorem says n mod17 is in {0,11,13,14,15,16}. Since 17|r, n=2*l^4-2 mod17, whose possible values for a unit l are {0,6,7,13}. Only 0 or 13 survives. Equivalently l mod17 is in {1,4,13,16} or {2,8,9,15}, respectively. In the second case the earlier prime-cofactor theorem forces n-30=510*P with P prime and coprime to 510.

Modulo 31, l-1=10 mod30, so n mod31 is the finite function F(a)=(17*(30*a)^10+2*a^4-2) mod31, a=l mod31. The residues a=2,6,11,13,14,17,18,20,25,29 give F(a) in {3,8,10,16}. Each such a is impossible for Good. At j=3,8,10,16 respectively, j divides n, and 31 divides n-j, so j*31 divides n-j. The paired-divisor lower bounds are 8,16,16,20, exceeding the budgets 5,10,12,18. The last exclusion uses the new 32|n, not merely W|n.

If a=12 or 19 then F(a)=14 and n-14=434*P with P prime coprime to 434. If a=9 or 22 then F(a)=30 and n-30=930*P with P prime coprime to 930. Indeed 14*31 and 30*31 are squarefree with divisor counts 8 and 16. Their paired lower bounds equal the budgets 16 and 32. For any prime p dividing the respective base A, (A*p)^2<n-j and the doubled divisor count of A*p strictly exceeds the budget; the quotient therefore shares no prime with A. Since n-j>A, multiplicativity gives the quotient exactly two divisors. Both predecessors are thus additional exact ties.

When F(a)=30 AND n=13 mod17, 30*17*31 divides n-30 and has 32 divisors. Its divisor pairs give tau(n-30)>=64>32. Therefore these joint classes are excluded, and if a=9 or22, Good necessarily implies n=0 mod17. Because the gap 2*l^4-2 exceeds 30, these are actual successors of the attaining index. If r was a strict record, its next strict record occurs no later than n-30 in the joint rejected class. Similarly the four single-prime exclusions force a new strict record by n-j. The modulus W*17*31 has 16*16*30=7680 wheel-compatible parameter classes, of which precisely 16*(8*20-4*2)=2432 pass these specified mod17/mod31 restrictions. The count is of these necessary tests, not of Good endpoints.

## 3. Exact higher-power obstructions in the residue-13 branch

If n=13 mod17, Good forces n-30=510*P as above. In particular its 5- and 17-adic valuations must both be one. The expression n-30=r+2*l^4-32 shows, since 25|r, that 25 divides n-30 exactly when l^4=16 mod25. Among l=1 mod5 this is the unique lift l=11 mod25. Hence that lift is impossible. For 17^2, the exponent in the term 17*(30*l)^(l-1) need only be taken modulo eight: in this branch l^4=-1 mod17 and 30^4=1 mod17, so (30*l)^8=1 mod17. Since l=3 mod4, l-1=2 or 6 mod8. The exact prohibited lifts mod289 are

    e=2: 15,144,145,274
    e=6: 8,19,270,281.

These tables follow directly from 17*(30*l)^e+2*l^4-32 mod289. Equivalently for each of the four base residues there is exactly one prohibited lift; the polynomial 2*l^4-32 has derivative 8*l^3 nonzero mod17, while the term multiplied by 17 is constant across a lift. This is an exact one-in-17 exclusion, not a sample. Similarly one-in-five is excluded modulo 25. The two lifts are independent by CRT. Among the 1152 wheel/mod17/mod31 classes in the residue-13 branch that pass section 2, each has 85 lifts modulo W*17*31*5*17, of which precisely 64 pass these two valuation conditions. This does not certify any of the surviving classes globally.

## 4. Infinite non-witness family surviving a strong local test

Let M=2730656728800 = 2^5*3^3*5^2*7*11*13*17^2*19*23. Let P0=31*M=84650358592800. The explicit prime seed l0=50678171 is certified by trial division from 2 through 7118 inclusive. gcd(l0,P0)=1. Dirichlet therefore supplies infinitely many prime l=l0 mod P0. For every such prime the modulus M and the exponent reduction for each prime power of M are fixed: all unit group exponents divide P0; at primes 2,3,5 the base 30*l is nonunit and the high power is zero. At 31 the exponent reduction modulo30 is also fixed. Thus

    n mod M = 2555650056960,
    n mod 17 = 13, n mod 31 = 30.

The entire paired-divisor sieve 2*tau(gcd(n-j,M))<=j+2 holds for all positive j: exact arithmetic checks 1<=j<2*tau(M)=13824; for j>=13824 the inequality follows from the divisor-count bound on gcd. This single modulus includes the additional powers of 2,3,5 and 17 and primes 19 and 23. It is stronger than the prior wheel and the residue-13 valuation tests. Nevertheless every member violates the true budget at successor n-30, since the additional prime 31 gives 64 divisors versus allowed 32. This is an infinite exact exclusion of actual scores despite passing the stated all-shift local sieve, not a claim of globally admissible endpoints. For actual strict r, it gives the earlier next-record bound n-30.

## 5. Verification boundary

Independent Python and JavaScript computations reproduce the unit enumeration, small tables, valuation lifts, exact seed primality and 13,823 finite paired-sieve checks. The Lean draft copies the verified divisor-packing/cofactor lemmas and contains finite modular bridges and shift/cofactor statements. Its integration with the exponent-product argument, periodicity, and Dirichlet is not kernel verified. Local lake is absent, direct Git DNS failed, and the upstream pin refresh returned HTTP 429. The earlier canonical guard CI is green but does not verify this file. No independent subagent tool is available. Do not claim root solved, submitted or merged. Remaining: l|r with degree>4, the degree-four classes passing these necessary tests, arbitrary distinguished primes and general records, and compilation of accumulated support sources.
