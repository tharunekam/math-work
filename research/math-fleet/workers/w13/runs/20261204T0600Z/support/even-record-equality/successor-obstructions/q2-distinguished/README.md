# Distinguished prime 2: complete degree-six structure and actual successor exclusions

Isolated delegated W13 support, reservation 7de50ff44642f676a857ae0500d56dffd53bb0f7; preserve registered W49 generation 4 and W13 principal state. Ordinary mathematical proof and exact independent arithmetic replays; new Lean bridge is a draft, not kernel verified. Root remains open.

## Hypotheses and representation

Let W=360360, tau count positive divisors, Good(n) mean tau(n-j)<=j+2 for 0<j<n. Suppose ell>13 is prime, d>=1, tau(r)=2*ell^d, n+2=r+2*ell^d, W|n, and the unique odd-exponent prime of r is 2. Write A=ell^d and e=ell-1. Since n is divisible by 4 and A odd, 4|r. Unique factorization gives
- v_2(r)=2*ell^h-1 with h>=1 (h=0 would give v_2(r)=1);
- every odd prime p|r has v_p(r)=ell^h_p-1, h_p>=1;
- h+sum h_p=d.
In particular r=2*B^e, where B contains 2^(2*(1+ell+...+ell^(h-1))) and each odd prime p has exponent 1+ell+...+ell^(h_p-1). The squared factor of 2 in B is essential; it is not merely one factor of 2. Every distinct prime of r consumes a unit of d. As v_2(r)>=33, r is divisible by 16 and A=1 mod4. For all p|W with p odd the wheel implies B^e+A=1 mod p.

## Forced support and exclusion of low degree

As e is even, B^e is a square. Modulo 3, if A=2 then 1-A=2 is a nonsquare; hence A=1 and 3|B. Modulo 5, if d even, A in {1,4}, and 1-4=2 is a nonsquare. If d odd, A=1 mod4 forces ell=1 mod4; hence e multiple of 4 and B^e is 0 or 1 mod5. The latter would force A=0, impossible. Thus A=1 mod5 and 5|B for every d. In particular 2,3,5|r.

If d odd, A=1 mod3,4,5 forces ell=1 mod3,4,5 because the corresponding unit groups have orders 2,2,4, each coprime to d. So ell=1 mod60. For p=7,11,13, p-1 divides 60, and if B were a unit then B^e=1 mod p, forcing A=0 mod p, impossible. Therefore all six wheel primes 2,3,5,7,11,13 divide r and d>=6. Odd d consequently means d>=7. Each is present to an exponent large enough to contain the wheel prime powers. Hence W|r, and W|n is equivalent to 180180|A-1. If gcd(d,60)=1 this is equivalent to ell=1 mod180180, because the exponent of the unit group mod180180 divides 60.

If 4|d, A is a fourth power mod13, so A in {1,3,9}; 1-3=11 and 1-9=5 are nonsquares, forcing 13|r. If 6|d, A=1 mod7 and A in {1,12} mod13, with 1-12=2 a nonsquare; hence 7,13|r. Degrees 1,2 impossible by 2,3,5; degrees 3,5 impossible by the odd restriction. At d=4 the required primes are 2,3,5,13; exhausting the degree gives r=2*780^e. But 780=-1 mod11, e even, hence B^e=1 and A=0 mod11, contradiction. Thus d>=6 for every q=2 attaining index, without assuming Good.

## Exact degree six

Six divides d, so 2,3,5,7,13 are mandatory. The base with each degree contribution one is C=4*3*5*7*13=5460. The spare degree is either (i) a new prime p not in this set, B=C*p, or (ii) a single elevated degree at one of those five primes, B=C*p^ell for odd p or B=C*2^(2*ell) for p=2. All have the exact divisor count, not just a square-class bound.

Mod5 requires ell^6=1, so ell=1 or 9 mod10. Unless 11|B, ell=1 mod10 is impossible (B^e=1 mod11). Thus ell=9 mod10 when B is a unit mod11, and the remaining equation there is B^8+ell^6=1. For the elevated patterns p=2,3,5,7,13, the possible B residues are respectively 1,5,3,10,2 (since C=4 mod11 and ell=9 mod10). The required sixth powers are respectively 0,8,7,0,9. The nonzero sixth powers mod11 are 1,3,4,5,9, so only elevation at 13 survives, with ell=2 or 9 mod11. For the new-prime branch p=11, the condition is ell=1 or 10 mod11. For p>13, the unit calculation gives exactly:
- ell=2 or 9 mod11 and p=5 or 6 mod11;
- ell=3 or 8 mod11 and p=1 or 10 mod11.
In both cases ell=9 mod10. In particular p cannot equal ell, since the table has no diagonal pair. This proves ell does not divide r at degree six. Conversely these congruences, together with ell^6=1 mod13 (ell a quadratic residue mod13), and the mod5 condition, imply the wheel; r already contains 2^3,3^2,5,7,13; sixth powers of units mod9 and 7 equal 1. There are no hidden conditions for W|n.

The two fixed patterns are r=2*60060^e (p=11) and r=2*(5460*13^ell)^e (elevated 13). They have respectively 3456 and 1728 wheel-unit classes mod W; the four other elevation patterns have zero. The arbitrary free-prime form remains and has the exact residue restrictions above. This is an exhaustive structural classification at degree six. If ell|r, d>=7; for d=7 exactly r=2*(60060*ell)^e and the wheel is equivalent to ell=1 mod180180 by odd-degree exhaustion and gcd(7,60)=1.

## Actual successor obstruction for fully wheel-supported degree six

Take r=2*60060^e, d=6, ell>17 (the ell=17 case is not included in the following nonzero mod17 table). The wheel-compatible ell satisfy ell=+-1 mod5, ell=+-1 mod11, ell^6=1 mod13. Also r divisible by 16*9*25*7*11*13, A=1 mod8 for even d, hence 2W|n. Since 60060=-1 mod17, e even, n=2*ell^6 mod17. This belongs to the nonzero square residues {1,2,4,8,9,13,15,16}. Prior W13 mod17 necessary residues leave 13,15,16, and 16 is now impossible: 272=16*17 divides n-16, 2*tau(272)=20>18. All shifted numbers here are larger than the square of the indicated divisor; each divisor of the known factor pairs injectively with a strictly larger complementary divisor. These are actual violations of tau(n-j)<=j+2. In the surviving mod17 branches prior W13 prime-cofactor theorem requires n-30=510*P or n-15=255*P, with P coprime prime.

There are two further exact repeated-factor failures. If n=13 mod17 and n=5 mod25, 2550=6*25*17 divides n-30, so tau(n-30)>=48>32. If n=15 mod17 and n=15 mod25, 1275=3*25*17 divides n-15, so tau(n-15)>=24>17. In each case j<2*ell^6-2, hence n-j>r and its score exceeds r+tau(r)=n+2. If r is an actual strict record the next strict record occurs no later than that n-j. This does not assume the attaining index is a strict record.

## Exact limit of the specified local test

Set M=2*W*17*5=61261200. The paired sieve at every positive shift is 2*tau(gcd(n-j,M))<=j+2. Since tau(M)=720, all j>=1438 pass automatically. Under the fixed pattern there are 8 choices of n mod17 and 5 choices of n mod25, each realized by CRT as a unique multiple of 2W mod M. Independently replay every j=1,...,1437 in all 40 cells; the exact failure rows are in the replay output. Precisely eight cells pass: n mod17=13, n mod25 in {0,10,15,20}; or n mod17=15, n mod25 in {0,5,10,20}. No assertion about a modulus larger than M.

The count is exact: 3456 wheel classes each have 2*16*5=160 unit lifts mod M. On each lift ell^6 mod25 runs through five values once per lift mod25, while 2*ell^6 mod17 runs through eight values twice per unit choice. Thus each cell contains 13824 unit classes, so 110592 of 552960 survive (20%). CRT seed a=41081041 mod M produces the first repeated-5 failure; a=11531521 mod M the second. Both are coprime to M, so Dirichlet yields infinitely many primes in each progression. The eight surviving cells likewise each have explicit coprime seed a in the replay, giving infinitely many exact attaining indices passing this entire local paired test. No claim that any such index is a strict record or gives Good. All failures correspond to actual successors since j<=1437<2*ell^6-2 and n-j>M^2 for ell>17.

## Status and residual gap

Two independent exact implementations (Python divisor enumeration and JS factorization) agree byte for byte. The finite tables and shift bridge are represented in Q2Distinguished.lean; full exponent factorization and modular period proof are presently ordinary mathematics, not kernel-checked. Local lake is absent (exit 127); direct Git upstream DNS resolution failed. The old canonical guard is successful but not evidence for this new source. No owner transfer, root proof, official checker acceptance, or upstream PR. Next obligations: formalize accumulated bridges in pinned owner-scoped research CI, then attack the remaining degree-six free-prime and elevated-13 branches, the eight local survivors, and higher degrees; do not repeat this wheel scan.
