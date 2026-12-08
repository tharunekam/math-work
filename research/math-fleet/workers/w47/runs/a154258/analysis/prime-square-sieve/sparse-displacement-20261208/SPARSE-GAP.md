# Sparse square-centre gap: a subexponential displacement obstruction

This is a new refinement of the dense primorial progression in
`all-square-translates/primorial-gap.md` (811758547f137f66c8e767d7f079c7babfae8ce1).
It attacks the H2 child of the submitted prime-square reduction, not the separate
squarefree characteristic census, and does not prove H2 or the A154258 root.

**Theorem.** There is an absolute constant c>0 and an unbounded sequence of
odd prime roots m such that no eligible odd prime summand in m²+2 lies at
absolute distance at most exp(c (log m)^(1/3)) from m². In particular,
no fixed power of log m can be a uniform displacement bound for H2,
even restricted to the single input m²+2 at prime roots. This is a statement
of nonexistence within the specified displacement, not a claim that the input
has no representation elsewhere.

## Explicit elementary modulus

For an integer B>=4, let H_B be the set of distinct even eligible shifts
h=F_i+F_j² with i,j>=2, at least one Fibonacci term odd, and h<=B+2.
The least shift is 2, and 4 is also eligible (F_4+F_2²).
For every h in H_B with h>4, select any integer divisor q_h>1 of h-3
(for example its least prime factor). Then 3<=q_h<=B-1.
Let P be any even common multiple of all q_h satisfying P>=2(B+1).
For the bound below choose the least power of two multiple of
lcm(2, all q_h) reaching 2(B+1). This choice gives
P<=2(B+1)*product_{h>4} (h-3): indeed if L=lcm(2,q_h), either L>=2(B+1)
and L<=2*product q_h, or the resulting P<4(B+1).
The latter is <=2(B+1)*product q_h because h=6 is eligible for B>=4
(F_3+F_3²=6 would have both even and is NOT eligible, but F_5+F_2²=6
is eligible, with F_5=5), so product q_h>=3.

Put A=P-1, D=A²-2, Q=P D, b=Q-A. We have 0<b<Q, b>B+D,
gcd(A,P)=1 and gcd(A,D)=gcd(A,2)=1, so gcd(b,Q)=1.
For any nonnegative integer m congruent to b modulo Q, m>=b;
m≡1 (mod P), m≡-A (mod D), and m is odd.
For a putative prime summand p=m²+2-h:
- h=2 gives p=m², with proper divisor m.
- h=4 gives p=m²-2, divisible by D.
- h>4 gives p=m²-(h-2), divisible by q_h because m²≡1 (mod q_h)
  and h-2≡1 (mod q_h).

All the exhibited divisors are proper: m>=b>B+D and P<=D,
h-2<=B, so p>=m²-B>max(m,D,P)>1.
An odd prime representation of m²+2 has h even and h>=2. Therefore a
prime at distance <=B from m² would have h in H_B, which is impossible.
This verifies the entire exclusion in every member of a reduced class,
including its first representative; no primality assumption on m is used.

## Size and passage to prime roots

The elementary doubling inequality F_(k+2)>=2F_k for k>=2 gives
F_i>=2^floor((i-2)/2). Hence for h<=B+2,
i<=2 log_2(B+2)+3 and j<=log_2(B+2)+3.
Consequently |H_B|=O((log B)^2), including collisions only once.
From Q=P((P-1)²-2)<P³ and the product bound,
log Q <=3[log(2(B+1))+|H_B| log(B+1)] = O((log B)^3).
In contrast the earlier dense construction has a bound exponential in B.

Linnik's proved least-prime theorem: there are universal C,L>0 such that
a reduced class b mod Q, Q>=2, has a prime m<=C Q^L.
See U. V. Linnik (1944), *On the least prime in an arithmetic progression I*,
Mat. Sbornik 15, 139–178; precise modern statement e.g.
https://doi.org/10.1080/00029890.2022.2116250, Theorem 1.
Apply it to the class above. The bound P>=2(B+1) implies b→infinity
as B→infinity, hence the selected prime roots are unbounded, odd and
eventually >=23. The input n=m²+2 is in the registered H2 restriction
(use i=j=2, and m²+2<(m+1)²). There is a constant K>0 such that
log m<=K(log B)^3 for all sufficiently large B. Thus
exp(K^(-1/3)(log m)^(1/3))<=B. The explicit exclusion proves the theorem.
It also excludes every polynomial-in-log(m) radius uniformly, since
exp(c(log m)^(1/3))/(log m)^A→infinity for any fixed A.

The analytic corollary uses the classical theorem of Linnik; neither it nor
the new elementary modulus is claimed to have a new Lean kernel receipt.
An independent integer replay of the modulus and the three explicit prime
roots is supplied with this work. The unrestricted H1/H2 and A154258
remain open. This is an obstruction to a restricted proof strategy, not a
counterexample to the conjecture.
