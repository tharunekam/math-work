# Distinguished prime 17: exclusion of the first three half-gap degrees

Isolated W13 support for Erdos647.erdos_647, reservation c07fe5ffa3836ad3f04f28a7c1a2a65c266f8527. Registered W49 generation 4 and principal W13 state are unchanged. No authenticated site ownership is asserted. No root proof.

Write tau for the positive divisor count, W=360360, A=l^d, T=2A. Assume l>17 is prime, d>=1, r>0, tau(r)=T, n=r+T-2, W|n, and the unique odd-exponent prime in r is 17. By the exponent-product formula, every other prime exponent is l^h-1 (h>=1), the distinguished exponent is 2*l^h-1 (h>=0), and the sum of all h is d. In particular r=17*B^(l-1), and every distinct prime of r other than 17 consumes at least one unit of d. Also 2|B since r is even. This is the same representation as in the preceding q=13 work; no need to reprove its general form here.

## 1. Unconditional degree restriction (no Good or l not dividing r assumption)

Since r=17*s^2, r mod3 is either 0 or 2. But r=2(1-A) mod3, and A is a unit modulo3. If A=2 mod3 then r=1 mod3, impossible. Hence A=1 mod3, 3|r, and v3(r)>=l-1>=18. Since 9|n, A=1 mod9 follows.

If d is odd and l=3 mod4, the equality gives r=4 mod8 (A=3 mod4), hence v2(r)=2 and 3|tau(r), impossible. Thus odd d implies l=1 mod4. If d is even, A mod5 is 1 or 4; A=4 gives r=4 mod5, not among the residues {0,2,3} of 17*s^2. Thus A=1 mod5 in the even case. If d is odd, 4|(l-1) and r=17*B^(l-1) is 0 or 2 mod5 (Fermat). The latter would give A=0 mod5, impossible. Thus A=1 mod5 also in this case. In either case 5|r. For odd d, A=1 mod5 additionally implies l=1 mod5 by the order of a unit mod5, so l=1 mod20.

We have shown that 2,3,5,17 all divide r, so d>=3. If 3|d then A is 1 or -1 mod7, since every nonzero cube mod7 is +/-1. The latter gives r=4 mod7, impossible for 17*s^2 whose mod7 residues are {0,3,5,6}. Therefore A=1 mod7 and 7|r, requiring d>=4. In particular d=3 is impossible. Combining cases, **d>=4** always. This excludes the entire distinguished-17 prime, square, and cubic half-gap branches, including cases where l divides r. More generally if 3|d then 7|r. The degree restrictions are structural, not a finite scan.

## 2. Exact prime cofactor at shift 15

Now additionally assume l does not divide r, and Good(n): tau(n-j)<=j+2 for each 0<j<n. Fermat yields r=17 mod l, and n=15 mod l. Thus x=n-15=r+2*l^d-17 is divisible by 3*5*l because 15|n and l>17. It exceeds r. Write x=3^a*5^b*l^c*Q with a,b,c>=1 and Q coprime to 15*l. At shift 15 the exact divisor budget is (a+1)(b+1)(c+1)*tau(Q)<=17.

If Q=1, each exponent is at most 3 and at most one of a,b,c exceeds 1 (two exponents >=2 would already cost 18). Since l>5, x<=15*l^3. But r>=17*2^(l-1)>15*l^3 for all integers l>=19: direct at 19, then (l+1)^3/l^3<2. Contradiction. Thus Q>1, tau(Q)>=2. Each exponent must equal one, since increasing one raises the base count to at least 12, and doubling it exceeds 17. Hence tau(Q)<=2 and Q is prime. Consequently **x=15*l*P**, P prime distinct from 3,5,l, and P>l^2. There is no prime-square alternative. Every prime t outside {3,5,l} with t|x and 15*l*t<x is an actual obstruction. If d>=4, x>r so the shift is indeed between r and n. The result is stronger than requiring only the paired-divisor estimate at shift 15.

## 3. Infinite exact exclusions at degree four, despite separate sieve passes

Take l=12941 (prime, trial division), d=4, and primes p congruent to 49965201001 modulo 88604956440 = W*19*l. The residue is a unit; the explicit prime seed p=404385026761 is certified by exhaustive trial division up to its square root. Dirichlet gives infinitely many primes in this reduced progression. Put r=17*(30*p)^(l-1), n=r+2*l^4-2. Every p is distinct from 2,3,5,17,l (all positive members exceed these primes), so the divisor formula gives tau(r)=2*l^4 exactly and l does not divide r. The wheel congruence and following residues are constant throughout the progression, by modular exponentiation (the missing 2-power in the modulus does not matter because r is a multiple of 64; 17 divides r regardless of p).

* L=lcm(W,64,17,19)=931170240: n mod L=661620960, with 2*tau(L)=2688.
* W*l=4663418760: n mod (W*l)=860900040, with 2*tau(W*l)=768.
* lcm(L,l)=12050274075840: n mod this modulus=3894815564640, with 2*tau=5376.

The two separate modulus tests 2*tau(gcd(n-j,M))<=j+2 pass for every positive shift j, using the finite cutoff j<2*tau(M) and exact divisor counting. Their combined modulus fails exactly at shift 15, where the doubled gcd count is 32 versus budget 17. Indeed 3*5*19*l divides x=n-15, and x>r>15*19*l, so the prime-cofactor theorem excludes every member. Alternatively the 16 divisors of 285*l and their 16 complements are distinct since (285*l)^2<17*2^(l-1)<=r; the inequality follows already for integer l>=29 by base check and doubling. Thus tau(x)>=32>17. This is an infinite actual successor exclusion, with the fixed gap 56092054132818720 and unbounded r. It demonstrates that degree four is the earliest structurally attainable degree even with these separate local sieve conditions. It does not imply any member is a globally Good endpoint or a strict record.

## 4. Verification boundary

Two independent exact arithmetic replays (Python trial factors and modular pow; JS divisor pairs and binary modular power) check the square-residue tables, exponent-budget triples, progression certificate, trial primality, and full paired-sieve cutoffs. They do not prove universal claims by sampling; the proofs are given above. The Lean draft supplies the finite residue and count bridges; exponent-product, Fermat representation, Dirichlet and large-number size integration are not fully formalized. Exact local compiler attempt and source hashes are included. No new CI trigger outside the isolated support path; prior canonical guard is not a verdict on this file. Remaining: q17 d>=4 outside the excluded family, l|r at the shift, arbitrary distinguished prime q and non-prime-power gaps. Root unsolved, no upstream submission.
