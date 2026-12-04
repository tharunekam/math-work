# Elementary Fermat-factor obstruction for linear-cofactor records

Ordinary mathematical proof and exact arithmetic certificates, not a checked Lean root. Existing claim preserved. This extends the dyadic-gap local admissibility packet to a **uniform actual predecessor exclusion**, not merely a constructed extra CRT failure. In particular, for a fixed odd part greater than one, the bound is quadratic in the exponent and applies to every sufficiently small prime cofactor, with no primitive-divisor theorem.

## The divisor-count theorem

Write tau for positive divisor count. Let c=2^t*u, t>=12, u positive odd. Define I=floor(log2(u)) and

    H(t,1)=t+13,
    H(t,u)=t+14+max(0,t-I) for u>1,
    D(t,u)=2^H(t,u).

Then tau(2^c-1)>=D(t,u).

Proof. Let F_i=2^(2^i)+1 and G_i=2^(u*2^i)+1. Repeated difference of squares gives

    2^c-1=(2^u-1)*product_{0<=i<t} G_i.

Every displayed factor is odd, and any two distinct displayed factors are coprime: if a common divisor divides G_i, the base 2^(u*2^i) is -1 modulo it, while its even power is +1 modulo it; divisibility by any later G_j then implies divisibility by 2. The same argument with +1 in place of -1 proves coprimality with 2^u-1. Also F_i divides G_i because u is odd.

For i=0,...,11 split F_i as follows. For i=0,...,4 use F_i itself. For i=5,...,11 use the following factors and the exact quotient of F_i by their product.

    5: 641
    6: 274177
    7: 59649589127497217
    8: 1238926361552897
    9: 2424833, 7455602825647884208337395736200454918783366342657
    10: 45592577, 6487031809, 4659775785220018543264560743076778192897
    11: 319489, 974849, 167988556341760475137, 3560841906445833920513

The exact arithmetic certificates check that each listed factor and quotient is >1, that the products divide the indicated F_i exactly, and that the resulting 25 factors are pairwise coprime with product 2^4096-1. There is no need to assert that any factor or quotient is prime. These factors are known from https://mathworld.wolfram.com/FermatNumber.html and https://www.fermatsearch.org/factors/faclist.php; the replays independently verify the properties actually used. For i>=12 use F_i itself. The count is 25+(t-12)=t+13.

If u>1, also use the factor 2^u-1>1. For i>=I, put X=2^(2^i). The quotient Q_i=(X^u+1)/(X+1) is >1 and congruent to u modulo X+1, by the finite alternating geometric sum evaluated at X=-1. Every prime q dividing X+1 has multiplicative order of 2 modulo q equal to 2^(i+1), because 2^(2^i)=-1 modulo the odd prime q, and the next squaring gives 1. Thus q>=2^(i+1)+1>u for i>=I. This last inequality uses u odd>1 and u<2^(I+1). Therefore gcd(F_i,u)=1 and gcd(F_i,Q_i)=1. Add Q_i for every I<=i<t. These additional factors are pairwise coprime with all previously chosen factors, since each is contained in its own G_i and coprime to F_i. Their product with all earlier factors divides 2^c-1. There are exactly max(0,t-I) such factors. The total is H(t,u).

Every subset of H pairwise coprime integers >1 has a distinct product dividing their product: cancellation of common factors and coprimality show no different subsets have equal products. Hence tau(2^c-1)>=2^H. This completes the proof for all t>=12, with no claims about unknown Fermat primes.

## Weighted offset exclusion, valid for arbitrary a

Let p be an odd prime, a>b>=0, r=2^a*p and n=r+2a. Exact attainment holds: tau(r)=2(a+1), r+tau(r)=n+2. Suppose a-b=2^t*u with t>=12 and u odd. At offset A=2^b*p,

    r-A=2^b*p*(2^(a-b)-1)>0.

The odd part p*(2^(a-b)-1) is divisible by the integer in the theorem, and is coprime to 2^b. Thus

    tau(r-A)>=(b+1)*D(t,u).

If p does not divide 2^(a-b)-1, coprimality with p gives the stronger 2*(b+1)*D(t,u). Consequently if (b+1)*D(t,u)>=2a+2+A, the index r is not a strict record; if the inequality is strict, n fails Good at the actual predecessor shift 2a+A. These are uniform exclusions for every odd prime p in the specified range, irrespective of other shifts or residues.

For b=0, the lower bound is even and the budget 2a+p+2 is odd, so the weak comparison already yields strict excess. In particular:

* For a=2^t, t>=12, every odd prime p<=8190*a-3 is excluded.
* For a=2^t*u, fixed odd u>1 and t>=max(12,I), D=2^(2t+14-I), exactly (2^(14-I)/u^2)*a^2. Therefore every prime p below any fixed smaller multiple of a^2 is excluded for sufficiently large t. For u=19, the coefficient is 1024/361>2, so every odd prime p<=a^2 is excluded for all t>=12.
* The offset b can be any nonnegative integer, not necessarily zero; this covers shifted exponent families even when a itself is not highly divisible by 2.

## Nonvacuous wheel-compatible infinite families

Let M=45045*17=765765. Set t=12+120h, h>=0, a=u*2^t. Since 2^120=1 mod M and a mod 120 is constant for these t (use mod 8 and mod 15), both a mod M and 2^a mod M remain constant. For u=1 choose p=478603; for u=19 choose p=1012106377. The replays establish both are prime by complete trial division and check at h=0 that 2^a*p+2a=0 mod M. This holds at every h. Also 64 divides n, so the required wheel and residue-17 conditions hold. The exact attainment follows from p odd and prime.

For u=1 at h=0, a=4096, D=33554432, predecessor budget=486797. For u=19 at h=0, a=77824, D=17179869184, budget=1012262027. The latter is well above the simpler 2^(t+13) bound, so the new quotient factors provide a genuine improvement. As t increases the lower bounds grow at least as fast as 2^t, whereas the budget is 2u*2^t+p+2, with p fixed; the strict inequality at h=0 therefore persists. Both are infinite families of genuine non-witnesses at arbitrary size, with no extra failure primes imposed by CRT. They do not claim all wheel-compatible indices are excluded.

## Verification and remaining obligation

Python exact product/accumulated-gcd replay and independent JavaScript pairwise-gcd replay agree on 15 generalized factor chains, 40 progression members and the two exact certificates; JavaScript additionally counts 9404 pairwise gcd checks. These verify the finite arithmetic data and test the general proof, not replace it. Lean draft implements the abstract coprime chain, monotonicity, weighted lower bound and contradiction bridge; it is NOT a compilation receipt or a completed formalization of all the elementary number theory above. No lean/lake/elan present; isolated network git lookup failed DNS. The canonical guard CI run 47282635380 was checked and its verify job succeeded. The previous research head triggered no push workflow. No authenticated site heartbeat or subagent tool was available; the public page remains open and reports zero active agents, which is not proof of authenticated ownership. No main STATE, site or operations claim change.

Root remains unsolved. The linear-cofactor families with p above the derived bounds, general unrelated low exponents, and actual all-shift witness/tail verification are outstanding. Do not repeat the completed low-range scans or submit this helper as a root. Compile the pending draft with the required current pins and integrate the elementary Fermat/order argument in the pinned environment.
