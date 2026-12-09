# Parameter-neighbor budget: adaptive omega cap and exact local equality classification

Isolated W13 delegated support, resumed expired support generation 1. W49 generation 4 remains registered in the operations registry; no principal lease or site claim was changed. The root is open. This is ordinary mathematics plus exact independent finite replays and an uncompiled Lean draft.

## 1. Adaptive theorem for every smaller positive parameter

Let N(P)=452(504P^2+1)^2+52 and suppose P>113 is prime, with the previously required square-residual prime chain (504P^2+1)/13 and 252P^2+1 prime integers, 360360|N(P), N(P) mod17 in {13,15}. A Good endpoint must satisfy tau(N(P)-j)<=j+2 at every positive j<N(P).

For every integer h with 1<=h<P, take the actual backward shift j=N(h). Direct expansion gives
N(P)-N(h)=455616 (P^2-h^2) C_h, C_h=252(P^2+h^2)+1.
Here 455616=2^6*3^2*7*113. The gcd of P-h and P+h divides 2: a common prime divides 2h and 2P, and P is prime and exceeds h; more precisely the gcd divides gcd(2h,2P)=2. Also gcd(P^2-h^2,C_h) divides 504h^2+1, by subtracting 252(P^2-h^2) from C_h. Both facts hold for every such h, rather than just a finite list of shifts.

Let omega(x) count distinct prime divisors. For all x>0, tau(455616*x)>=18*2^omega(x): in the factorization formula divide each core contribution (f+e+1) by 2 if the exponent e of x is positive, else by 1, where f is the fixed exponent of 455616. The minimum ratios at the four core primes 2,3,7,113 are respectively 4,2,3/2,3/2. Every noncore prime has ratio at least one. Their product is 18. Multiplication by C_h cannot decrease tau. Consequently the unconditional adaptive necessary condition is

    18*2^omega(P^2-h^2) <= N(h)+2  for every 1<=h<P.

This bounds the total distinct prime count of the two parameter neighbors (with shared 2 counted only once). It is an actual all-parameter obstruction, not a density estimate, and it is not sufficient for goodness.

## 2. Stronger uniform cap at h=1

Here j=N(1)=115271352, budget B=115271354, and C=252P^2+253. Write P^2-1=2^a 3^b 7^c 113^d D with D coprime to these four primes. Then a>=3,b>=1 since P is odd and coprime to 3. The wheel implies P=+-2 mod5 by reducing N(P) mod5, so 5 divides neither P^2-1 nor C. C is coprime to 2,3,7. The gcd of C and P^2-1 divides 505=5*101. If C had no prime factor outside the union of the fixed core and P^2-1, it would equal 101^e*113^f. Mod7, C=1, 113=1 and 101 has order 6, so 6|e. Mod3, C=1 and both 101,113 are -1, hence e+f even, so f even. This would make C a square. But C=-P^2 mod11, a nonsquare for P>113 prime (the finite square-residue check is replayed). Contradiction. Thus C contributes at least one fresh prime outside the fixed core and P^2-1.

Writing k=omega(D), we obtain
2(a+7)(b+3)(c+2)(d+2) tau(D) <= B,
and hence 2(a+7)(b+3)(c+2)(d+2) 2^k <= B.
The four presence cases for c,d have minimal prefactors 320,480,480,720, corresponding caps on k of 18,17,17,17 and caps on omega(P^2-1) of 20,20,20,21. In particular every Good endpoint in this branch has omega(P^2-1)<=21 (no asymptotic cutoff beyond P>113).

## 3. Exact equality restrictions

If omega(P^2-1)=21, necessarily c,d>0 and k=17. By the numeric inequality the only core exponent tuples (a,b,c,d) are (3,1,1,1),(4,1,1,1),(5,1,1,1). Indeed if a>=6, b>=2, c>=2 or d>=2 the minimum prefactors are respectively 936,900,960,960, all exceeding B/2^17. If D has any repeated prime, the ratio tau(D)/2^k is at least 3/2, excluded since even 720*2^17*4/3>B. Thus D is squarefree.

In addition C must be prime. A second fresh prime or repeated fresh prime contributes a factor at least 3/2 beyond the minimum factor two. An extra factor 101 already in D increases a squarefree D contribution by at least 3/2; a factor 113 increases the contribution from 3 to at least 4, i.e. by at least 4/3. No other core or overlapping prime is possible by the gcd and congruences above. Each of these is excluded by 720*2^17*4/3>B. Therefore C consists of one fresh prime with exponent one. The three exact divisor counts at shift N(1) are 94371840,103809024,113246208 respectively, all within the budget.

## 4. Exact local limit conditional on Schinzel H

For each a in {3,4,5}, the equality profile is locally admissible simultaneously at shifts 1,3,52,165,504,1069,1860,9205,N(1). This is NOT a proof of any actual parameter passing those shifts unconditionally, or a global endpoint.

Use the fourteen raw forms from shift1860-joint plus P-1,P+1,C:
P,Y=504P^2+1,R=252P^2+1,A165=336P^2+1,B165=1008P^2+1,L=12P-1,M=12P+1,C9205=1008P^2+11,N-1,N-3,F1069=1008P^2-1,G1069=1008P^2+5,A1860=504P^2-1,B1860=168P^2+1,P-1,P+1,C=252P^2+253.
The total degree is 33. The new linear forms are irreducible; C has no real root, so is irreducible over Q. The old irreducibility proofs (including the two quartic mod-prime certificates) are recorded in joint-165-9205 and shift1069-joint. The fixed-content and CRT transformation preserves irreducibility over Q.

At 2 prescribe P=1+2^(a-1) mod 2^a. Then v2(P-1)=a-1 and v2(P+1)=1. At 3 prescribe P=4 mod9, at 5 P=7 mod25, at 7 P=8 mod49, at 11 P=14 mod121, at 13 P=3 mod169, at 17 P=4 mod289, at 19 P=2 mod19, at 23 P=3 mod23, at 29 P=4 mod29, at 31 P=4 mod31, and at 113 P=114 mod113^2. The exact valuations of all seventeen forms are verified in the two independent scripts, including all other forms being units after prescribed content removal and the wheel/residue-17 conditions. In particular v3(P-1)=v7(P-1)=v113(P-1)=1; the first fourteen forms have precisely the minimal cores of the old prime-residual cases except v17(G1069)=1.

Take the fifteen explicitly trial-division-certified primes greater than B in the replay output. For each q choose P=1+q mod q^2. This forces exactly one q in P-1, and all other sixteen forms are q-units, as checked independently. CRT combines every chosen congruence. The modulus contains every selected prime to one higher exponent than each assigned valuation. In the substitution P=P0+Mt divide each raw form by its prescribed content; this gives integer polynomials, all units modulo selected primes. At every unselected prime ell>=37 the leading coefficients are units (all raw leading coefficients use only selected primes), and at most 33 residues are roots. Thus the seventeen normalized integer forms are locally admissible and irreducible.

Under Schinzel H they simultaneously take arbitrarily large prime values. Then the fixed fifteen primes and the two prime quotients of P-1 and P+1 give exactly seventeen distinct primes in D; the two quotients are distinct since gcd(P-1,P+1)=2. All variable primes eventually exceed the fixed primes. C is prime and cannot coincide with a neighbor factor by the gcd bound. The first eight exact divisor counts are 2,4,54,64,504,16,96,64, respectively; the ninth is the exact equality count from section 3. They satisfy all nine selected budgets. The cap of 21 therefore cannot be improved using just these budgets if H holds. No finite set of checked shifts is treated as global coverage, and no simultaneous-prime conjecture is used in the necessary upper bounds.

## Verification and remaining work

Python 3.13.5 replay.py and Node v22.16.0 independent.js independently ran with exit 0 and byte-identical stdout. Python uses bit lengths and full bounded exponent enumeration; Node uses repeated doubling and explicit monotone coordinate exclusions. Both use exact integer valuations and trial division for the fifteen primes. The Lean draft contains exact polynomial identities, a finite square certificate, and abstract arithmetic budget inequalities; the number-theoretic valuation bridge, CRT and complete proof remain ordinary mathematics, not kernel checked. Local lake command returned 127 (missing lake); local GitHub checkout failed DNS. Public site confirms the exact root remains open and FormalConjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Complete refreshed Lean/Mathlib pins unavailable locally; prior canonical type guard run 47282635380 completed successfully but is not a check of this source. Prior push 12d416d had no push-triggered workflow. No subagent execution interface was available; independent replays used instead. Next: compile the accumulated drafts through owner-scoped pinned CI; exploit adaptive simultaneous neighbor bounds for varying h to target exceptional parameters. This is a new uniform family restriction and a conditional local sharpness certificate, not a full root proof. No submission or claim release.
