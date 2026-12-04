# Unbounded dyadic attaining gaps: exact local admissibility and a prime-half-gap exclusion

Delegated support for Erdős 647, root open. This is an ordinary mathematical proof, not a kernel-checked root or an upstream submission. It extends the previous gap-six and gap-eight local barriers to an unbounded set of even gap sizes. In addition it excludes entire infinite classes of prime-half gaps by exact factorization and congruences, without a bounded endpoint search.

Write W=360360, tau for the positive divisor count, f(m)=m+tau(m), and Good(n) for tau(n-j)<=j+2 at all 1<=j<n. An attaining index r has f(r)=n+2, hence gap k=n-r=tau(r)-2. It is strict if every earlier positive index has smaller score.

## 1. Uniform prime-half-gap restriction

Assume W|n, r>0 is attaining, k=2*l-2, and l>3 is prime. Then k is divisible by 4. If k=4 mod 8, v2(r)=2 and 3|tau(r)=2*l, impossible. Thus a=l-1 is divisible by 4 and k=2a. The multiplicative partition of 2*l is either a single factor or the two factors 2,l. Since 4|r, the only possibilities are r=2^(2*l-1) or r=2^a*p with p an odd prime. The first is impossible: modulo 3 its endpoint is 2+2a=2*l, nonzero.

For the remaining r=2^a*p, n=2^a*p+2a. Every odd prime in {3,5,7,11,13} dividing a must be p, and conversely if p is in that set then p|a. If p is 5 or 11, reducing n modulo 3 yields a=2 mod 3, so l is divisible by 3, a contradiction. If p=7, reducing modulo 5 (a divisible by 4) gives a=4 mod 5, so l is divisible by 5, again impossible. Consequently either gcd(a,45045)=1 and p is outside the wheel, or p=3 or 13. In the latter two cases the exact wheel conditions are:

  p=3:  a=141276 mod 180180;
  p=13: a=114556 mod 180180.

Derivation for p=3: a=0 mod 3; a=0 mod 4; then 2^a=1 mod 9,7,5,13. The congruences n=0 give a=3 mod 9, a=1 mod 5, a=2 mod 7, a=5 mod 13. Since a is even and a=1 mod 5, a=6 mod 10, so 2^a=9 mod 11 and a=3 mod 11. For p=13: n modulo 3 gives a=1 mod 3; hence a=4 mod 12. Then 2^a=7 mod 9, =1 mod 5, =2 mod 7, and n=0 gives a=4 mod 9, =1 mod 5, =1 mod 7. As before a=6 mod 10, so 2^a=9 mod 11 and a=2 mod 11; also a=0 mod 13. CRT of moduli 4,9,5,7,11,13 gives the stated two classes. The congruences suffice for W|n and are not conditions on actual strictness or Good. Both a+1 residue classes are reduced modulo 180180; Dirichlet supplies infinitely many prime l in each, so this classification cannot be converted into nonexistence of all equality indices. In the free p case Dirichlet gives unbounded equality indices for every fixed allowed a with l prime, since p must be congruent to -2a*(2^a)^(-1) modulo 45045, a reduced class. If n is Good and large enough for the previous mod64 lemma, then a=0 mod 8 or a=28 mod 32, because n=2a mod 64 (a>=6); no other residue of a=4 mod 8 is possible. For a=4 the existing gap-eight result applies directly; the mod64 deduction here is asserted only for a>=6. No universal strict-record claim is made.

## 2. All dyadic gap sizes k=2a with a=2^t, t>=3

Here a+1 need not be prime. Fix t>=3, a=2^t, k=2a=2^(t+1). Let L be ANY positive finite test modulus. Enlarge L to a modulus M divisible by W and 2^(a+1), writing M=2^E*M_odd (E>=a+1). We construct infinitely many prime p such that n=2^a*p+k is divisible by W, has actual equality at r=2^a*p with tau(r)=2(a+1)=k+2, yet passes every paired-divisor gcd test

    2*tau(gcd(n-j,L)) <= j+2   (all 1<=j<n).

Moreover for j>k the left side is <=j, so no earlier tie or violation is detected by that test. The construction will make actual strictness fail at j=k+1.

Choose p=-1 mod 2^(E-a) and p=-k*(2^a)^(-1) mod M_odd (the latter condition is vacuous if M_odd=1). These are reduced classes, since k is a power of 2. Thus n=k-2^a mod 2^E and n=0 mod M_odd. Also n=0 mod 8, so W|n. For every positive j define

    D_j = 2^v2(j+2^a-k) * oddpart(j).

The argument of v2 is positive, since 2^a>k. The odd part of gcd(n-j,M) divides oddpart(j); the 2-part divides 2^v2(j+2^a-k), by the congruence modulo 2^E, including the case the valuation reaches E. Hence gcd(n-j,L)|gcd(n-j,M)|D_j. It suffices to prove the following elementary budget for every j>=1:

    2*tau(D_k)=k+2;
    2*tau(D_j)<=j+2 if j<k;
    2*tau(D_j)<=j if j>k.

At j=k, D_k=2^a, proving equality. If v2(j) differs from v2(k)=t+1 then v2(j+2^a-k)<=v2(j), since v2(2^a-k)=t+1 (a>t+1). Thus D_j|j. For every j>=7, 2*tau(j)<=j: for odd j the proper divisors are at most floor(j/3); for even j>=8 the positive proper divisors are at most j/2 but j/2-1 is not a divisor (otherwise it divides 2). The small j=1,...,6 satisfy 2*tau(j)<=j+2 by direct calculation. This proves these cases.

Otherwise j=k*u for odd u>=3 (u=1 was handled). Put h=v2(u-1)>=1. If t+1+h<a, then v2(j+2^a-k)=t+1+h, so tau(D_j)=(t+2+h)*tau(u). Pairing divisors gives tau(u)<=2*sqrt(u). Also u>=2^h+1, and

    (t+2+h)^2 <= 2^(2t-2)*(2^h+1).

For t=3,h=1 this is 36<=48. Incrementing h increases the square by a ratio at most (7/6)^2<5/3, while the right-hand ratio is at least 5/3 for h>=1. Incrementing t increases the square by at most (7/6)^2 while the RHS quadruples. This proves the inequality for all t>=3,h>=1. Consequently 2*tau(D_j)<=4*(t+2+h)*sqrt(u)<=2^(t+1)*u=j.

If t+1+h>=a, then j-k>=2^a and j>=2^a>=256. Since j+2^a-k<2j, its 2-adic valuation is at most log2(2j). Therefore

    2*tau(D_j) <= 4*(2+log2(j))*sqrt(j/k) <= j.

For the last inequality, k>=16 and 2+log2(j)<=sqrt(j) for j>=256: writing b=floor(log2(j))>=8, b+3<=2^(b/2) by induction starting at b=8, since (b+4)/(b+3)<=12/11<sqrt(2). This completes the all-j budget.

To force actual failure, select t+2 distinct primes q_i outside M and greater than k+1. Add the unit congruences p=(2^a)^(-1) mod each q_i, compatible by CRT. Dirichlet now gives infinitely many genuine primes p in the resulting reduced class, chosen large enough that n>k+1. Since each q_i divides n-(k+1)=2^a*p-1, the actual divisor count is at least 2^(t+2)=2k>k+3. Thus f(n-k-1)>n+2=f(r): the actual earlier index defeats both strictness and Good. This is a genuine infinite non-witness construction, not a finite sampled search. It shows that arbitrary fixed finite moduli cannot exclude this entire unbounded set of even gap sizes using the doubled gcd divisor test and strict earlier tie test. It is stronger than exhibiting locally compatible residues with no actual attaining index.

## 3. Exact local admissibility for actual finite prefixes (conditional only)

For any fixed J>=k, take an odd modulus containing every odd prime q<=J to an exponent exceeding every v_q(j), j<=J; choose E>a and exceeding every v2(j+2^a-k) for these j. Ensure W divides 2^E times the odd modulus. Take p in the reduced progression from section 2 but WITHOUT the external failure primes. For each j<=J, the integer linear form F_j(z)=(n(z)-j)/D_j has no zero modulo any prime dividing the progression step or 2^a, by the exact prescribed valuations. (If an additional wheel prime exceeds J, its valuation in each j<=J is zero, so the same claim holds.) For every other prime q, q>J and each F_j has nonzero leading coefficient modulo q, so at most J forbidden residue classes. Thus the forms are jointly admissible. The form F_k is p itself. Under Dickson's conjecture there are infinitely many z with all F_j prime; as z grows these primes exceed the fixed factors of D_j, giving exact tau(n-j)=2*tau(D_j) for each j<=J. The true budgets and strict earlier comparisons hold within the fixed window. This conditional statement does NOT control all earlier predecessors or the tail of the root. No unconditional prime-tuple assumption is used in sections 1-2.

## Verification and next obligation

Python independently factors D_j at 15000 shifts (five dyadic gaps), checks the 9603 square inequalities and 992 logarithmic bridge inequalities, and constructs two exact large non-witnesses. A separate Python residue enumeration checks the prime-half classes over their full modulus. JavaScript independently counts divisors of odd parts, replays the arithmetic inequalities and exact residue classes, checks the two examples with deterministic 64-bit Miller-Rabin for each listed prime and exact BigInt multiplication, and verifies finite gcd-budget samples. The tests are sanity checks, not substitutes for the universal arguments above. The Lean draft formalizes only arithmetic bridges; Lean/lake/elan unavailable locally and network git lookup failed DNS. The previous research head has no push workflow run. No independent subagent or authenticated site heartbeat was available; the public page reports open and zero active agents but that is not authenticated ownership evidence. Operations registry still records original owner with expired lease; legacy target absent. We preserved that claim and used only the scoped support work item. The root remains open. A complete witness would require actual tail verification, and a full disproof would need a nonlocal obstruction beyond this entire dyadic family. Compile the new and prior drafts with the required pinned environment; do not repeat completed low-range scans.
