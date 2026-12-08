# Complete fourteen-prime chain and five new exact non-witness families

Isolated W13 delegated support. Root UNSOLVED; no transfer of principal W49 generation 4 or site claim. This extends the previous 8/16/24 necessity theorem to the entire fourteen-shift R2.H3 set (the upstream implication from stipulated prime cofactors is not this converse). It also yields five new algebraic obstructions at shifts 4,6,10,12,18. Ordinary mathematics plus exact arithmetic replays, not a kernel verdict.

## The full chain: necessary and sufficient for the fourteen actual budgets

Let L=720720, n>2^17+24, L|n, J={1,2,3,4,5,6,8,9,10,12,16,18,20,24}. Write tau for the number of positive divisors. For each j in J take D to be the complete prime-power part of n-j supported on the primes dividing j, and put c=(n-j)/D. The factors are coprime. Every prime dividing L but not j is absent from n-j. If v_p(j)<v_p(L), then v_p(n-j)=v_p(j); if equal, the valuation of n-j is at least that of j. Since the budget tau(n-j)<=j+2 implies tau(D)<=j+2, each valuation is at most j+1. The finite enumeration in chain.stdout.json shows that every D with those exponent constraints and tau(D)<=j+2 is at most 131072; hence c>1. (The enumeration is simply a product over at most two primes with explicitly bounded exponents.) Thus tau(c)>=2, so 2*tau(D)<=j+2. Exactly the following cores survive:

j : D
1 : 1
2 : 2
3 : 3
4 : 4
5 : 5,25
6 : 6
8 : 8
9 : 9,27,81
10 : 10,50
12 : 12
16 : 16,32,64,128,256
18 : 18,54,162
20 : 20,100
24 : 24

The quotient budget floor((j+2)/tau(D)) is always 2 or 3. In the former case c must be prime. In the latter, a composite c must be the square of a prime: a composite nonsquare has four distinct divisors 1,a,c/a,c. The only budget-3 rows, with a witness prime p for which D*x^2+j=0 mod p has no solution, are (j,D,p)=(1,1,3),(5,5,3),(9,9,7),(10,10,3),(16,16,3),(16,32,5),(18,18,7),(20,20,3),(24,24,7). All witnesses divide L; hence a square c is impossible. For example the row (16,32,5) reduces to x^2=2 mod5. The remaining finite square checks are directly reproducible. Therefore EVERY one of the 14 actual residual cofactors is prime, not just free of a finite set of primes.

Conversely if these exact cores occur and each residual cofactor is prime, then tau(n-j)=2*tau(D)<=j+2 for every j in J. This is an exact equivalence for these fourteen budgets only. The primes are pairwise distinct: each is > (n-24)/256 >512; a common prime divides a nonzero difference of shifts of absolute value at most 23. In particular every shifted integer in J has at most one prime factor exceeding 256, of multiplicity one. Any factorization n-j=u*v with u,v>256 contradicts Good(n): a prime c must divide one factor, forcing the other to be <=D<=256.

## Exact joint valuation profiles, strict-record ties, and local limitation

The exact valuation choices are coupled. For the 2-part there are five options a=v2(n-16)=4,...,8. At the 3-part, at most one of shifts 9 and 18 has valuation exceeding 2: either neither, or one has exponent 3 or 4. At the 5-part, at most one of shifts 5,10,20 has exponent exceeding 1: either none, or one has exponent 2. Thus there are precisely 5*5*4=100 possible profiles, all locally attainable. With M0=512*243*125*7*11*13=15567552000, the number of residues divisible by L is 32*27*25=21600. Exactly 31*25*22=17050 satisfy the displayed core bounds. The 2-part lift multiplicities are 16,8,4,2,1; the 3-part multiplicities are 9,6,2,6,2; the 5-part multiplicities are 10,4,4,4. These count exact residue classes, not prime tuples or Good endpoints.

The actual ties within J, conditional on all fourteen budgets, are always shifts 2,4,6; additionally 10 iff v5(n-10)=2, 16 iff v2(n-16)=8, and 18 iff v3(n-18)=4. No other shift in J ties. If the first attaining strict record is at n-k, then no such tie may occur at j>k (that would be an earlier attainment). E.g. k<10 rules out n=10 mod25 in the surviving classes; k<16 rules out n=272 mod512; k<18 rules out n=99 or 180 mod243. These are necessary record conditions, not sufficient to be a strict record.

All 100 profiles admit a full 24-form local prime-tuple model: choose n=16+2^a mod2^(a+1); for the 3-part choose n=0 mod27 if inactive and n=j+3^h mod3^(h+1) if active; for the 5-part choose n=0 mod25 if inactive and n=j+25 mod125 if active. Set n=0 mod p^2 for p in {7,11,13,17,19,23}. CRT gives n=N+Mt. For every j=1,...,24 the exact smooth core D_j on those nine primes is the chosen one for j in J, and exactly j for the other ten shifts. These cores divide M and all residual forms F_j=(N+Mt-j)/D_j are integer linear forms which are nonzero modulo every prime dividing M, by exact valuations. For p outside M, p>=29 and there are at most 24 forbidden roots. This proves joint local admissibility. Under Dickson's conjecture, simultaneous large prime values would give actual first-24 budgets for each of these 100 profiles, not a full root or any unconditional prime-tuple existence. The local calculation proves only the absence of a fixed-prime obstruction to these forms.

## Five doubly unbounded genuine exclusions that defeat all shifts of a fixed paired sieve

For each j in {4,6,10,12,18}, let p0=j+1, which is prime. Take E=b^7+p0, r=B^E with B prime, and n=r+E-1, so tau(r)=E+1 exactly. Select b and B in the CRT classes in families.stdout.json modulo
S=2^9*3^5*5^3*7^3*11^3*13^3*17^3*19^3*23^3=6395574394083959828872128000.
For the p0 component choose b=0 and B=1+p0 modulo p0^3. Then E=p0 mod p0^3 and (1+p0)^E=1+p0^2 mod p0^3 by the binomial theorem, so n=p0+p0^2 mod p0^3. At every other component p^h except p=7 choose B=1 and b^7=-p0 mod p^h; seventh power permutes the units since gcd(7,phi(p^h))=1 there. At p=7 when p0!=7, choose the smallest b mod343 for which E=0 mod7 and E mod343 is not 7,14,21; the explicit replay verifies existence in each case. Take B=1 mod343 there. All components are compatible by CRT, E is divisible by L, and B's class is reduced. Dirichlet supplies infinitely many B primes for every b in the fixed positive CRT class, with no assumption E+1 prime. The endpoint class N mod S is fixed for each family.

Now n-j=B^E+b^7=x^7+b^7, x=B^(E/7) an integer. For these enormous b, x>b and x>512, so x+b>256 and (x^7+b^7)/(x+b)>x^6/2>256. The factorization theorem just proved implies actual failure at j. In fact these families have D_j=j exactly at their obstructing j; the corresponding divisor count is at least 4*tau(j), which is strictly greater than j+2 for each of the five shifts. To see this directly: c is composite and nonsquare since n divisible L and c=-1 mod one of 3,7 (choose a prime dividing L/j and congruent 3 mod4, e.g. 3 for j=4,10, 7 for j=6,12,18). Coprimality gives the product bound. Since E-1>j, these are actual successors of the attaining r, not predecessors; if r were strict the next strict record occurs no later than n-j.

The exact paired smooth-part inequality 2*tau(gcd(n-k,S))<=k+2 holds for ALL positive shifts k in every family. To certify, it suffices to check 1<=k<=2*tau(S)=1966080, because the remainder is automatic. Python/NumPy slice valuations and independent Node direct valuation loops check all 9,830,400 finite cases and agree on the CRT values, 24 cores, maxima and empty failure lists. This is an all-shift limitation for this fixed S (not the earlier full 75-auxiliary-prime modulus). The proof of actual failure is algebraic, independent of the enumeration or Dirichlet. These are genuine exact attainment candidates, not actual strict records or Good endpoints.

## Verification scope

Both independent local arithmetic implementations agree exactly as JSON objects on the census, ties, 100 admissible profiles and all five families. The Lean draft provides the composite/nonsquare divisor lemma, finite core budget and modular witness table, large-factorization and score bridges; full valuation classification, CRT, and enumeration have not been kernel checked. Local lake env lean FullPrimeChain.lean returned 127, lake not found; direct GitHub DNS lookup failed. Existing owner-scoped CI requires a new authorized pinned run. Public site now shows zero agents and open root (observed December 8); authenticated site ownership was not refreshed. No principal acquisition or release; the existing claim records were not changed. Next: actual exceptional residuals without a usable algebraic factorization, or the arbitrary even linear-cofactor branch, plus compile the pending Lean drafts. No partial root submission.
