# Constructive aligned windows with small entire prime powers

Ordinary complementary research in tharunekam/open-math-agents only. This is
not a new exact-target proof, Lean check, independently reviewed artifact,
or solution of Erdős 396.

## Precise result

For every fixed L >= 19, real epsilon > 0 and integer K >= 1, there are
constants A,D,Q > 0 (integers, depending on the fixed inputs) and an infinite
family of endpoints N = A t^D - 1, with the following simultaneous properties.

* The exact R4 alignment holds with the logarithmic choice
  s = floor(log_2(L+1)); in fact A is a multiple of the admissible
  R4 modulus and of L!.
* Each normalized term r_c=(N+1)/c-1, 1 <= c <= L, is an integer > 1,
  is coprime to every prime <= L, and has at least K distinct prime factors.
  These normalized terms are pairwise coprime.
* For every prime p, the entire prime power p^{v_p(W_L(N))} is < N^epsilon
  once t is sufficiently large, where W_L(N)=product_{c=1}^L(N+1-c).
* For a fixed finite set S of primes, every p in S and every p <= L pays
  its full window valuation, and every shifted term passes its individual
  p-governor test. The same statement holds with a growing set of primes
  p <= kappa log N for some fixed kappa > 0.
* More quantitatively, for every sufficiently large real height X, at least
  c_0 X^{1/(2D)} distinct endpoints N <= X can satisfy all the above
  properties for the growing cutoff, where c_0 > 0 is fixed. This is a
  sparse polynomial family, not a density result for fully paid windows.

The remaining condition is payment at primes above the growing cutoff.
The construction does not assert any N with W_L(N) dividing C(N).

## 1. Exact alignment and exponent CRT

Use the unchanged R4 reduction, main snapshot
8f623148595bddcd476b3d1a2076435bd06abeba, blob
dc5d6dd8b3463f8d5600dea352d6ee35bd440c63:

https://github.com/tharunekam/open-math-agents/blob/8f623148595bddcd476b3d1a2076435bd06abeba/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean

The existing logarithmic_option gives the admissible s for L>=19; denote
the positive reduced-factorial alignment modulus by M. All its prime
divisors are <= L. Our construction deliberately uses stronger alignment
than M, so no improved small-prime payment theorem is being assumed.

Choose pairwise coprime squarefree integers m_1,...,m_L, each a product
of distinct primes > L, such that phi(m_c)/m_c < epsilon/2 and
tau(m_c) >= K. This is possible because the sum of reciprocals of primes
diverges, hence the product of (1-1/p) over any prime tail tends to zero.
Take sufficiently many consecutive available primes for each successive
m_c, making the sets disjoint; adding more primes also increases tau.
Set D=product_c m_c.

For each prime p<=L, choose a_p by CRT so that
a_p = v_p(c) mod m_c for every 1<=c<=L. Increase by multiples of D
until a_p >= max(v_p(M), v_p(L!), 2 floor(log_p L)+1).
Set A=product_{p<=L} p^{a_p}. For each c, all a_p-v_p(c)
are nonnegative multiples of m_c, so A/c=b_c^{m_c} for a positive
integer b_c. Since m_c divides D,

  N+1=A t^D,
  N+1-c=c(z_c^{m_c}-1),
  z_c=b_c t^{D/m_c}.

This uses one common t, not independently chosen normalized terms.
Take t divisible by D and, for a fixed filter, by product_{p in S} p.
Then N+1 is divisible by M, and the entire R4 alignment and height
hypotheses hold for large t (the fixed admissible s is unchanged).

## 2. Exact valuations and coprime cyclotomic blocks

For p<=L, a_p > v_p(c), so v_p(N+1-c)=v_p(c). Indeed
N+1-c=c(A t^D/c-1), and the parenthesized factor is -1 modulo p.
Consequently v_p(W_L(N))=v_p(L!) <= a_p. The elementary Catalan
integrality identity (N+1)|C(N) pays these primes directly.

Every shifted term m=N+1-c also pays its own valuation at p<=L:
put ell=floor(log_p L), k=ell+1. The bottom a_p digits of m equal
p^{a_p}-c; its digits at positions k,...,a_p-1 are all p-1.
They force at least a_p-k >= ell carries in doubling m, enough
for v_p(c)<=ell. This is the previous finite-filter low-block
argument, now applied to actual alignment. For p>L dividing t,
all normalized terms are -1 modulo p and c is a p-unit; no
valuation at p is required in the window or any shifted term.

The classical identity z^m-1=product_{d|m} Phi_d(z) gives
r_c=product_{d|m_c} Phi_d(z_c). For z_c>=3 each block is an
integer >1, since every complex root of Phi_d has modulus one and
the absolute value of every linear factor is >= z_c-1 >=2.

These blocks are pairwise coprime within a given r_c. If a prime
p divides two distinct blocks and p does not divide m_c, their
reductions share the root z_c mod p. The product x^{m_c}-1
would have a repeated root, contrary to the derivative
m_c x^{m_c-1}, which is nonzero at every root when p does not
divide m_c. If p divides m_c, p divides t, thus z_c=0 mod p
and z_c^{m_c}-1=-1 mod p, again impossible.

For c != d, a common prime divisor p of r_c,r_d would divide
both N+1-c and N+1-d and therefore c-d. It would be <=L,
contradicting the first paragraph. Thus the blocks across all
normalized terms are pairwise coprime, and none has a prime
divisor <=L. In particular each r_c has at least tau(m_c)>=K
distinct prime divisors, and the full window has at least LK
distinct prime divisors >L. No primality of an entire block
is required.

## 3. Bound on entire prime powers

Since m_c is squarefree, phi(d)<=phi(m_c) for every d|m_c.
Using the unit-circle roots again,

  Phi_d(z_c) <= (z_c+1)^{phi(d)}
               <= (b_c+1)^{phi(d)} t^{D phi(d)/m_c}.

The exponent of t is strictly below epsilon D/2. The fixed
finite multiplicative constants can be absorbed into the slack
between epsilon/2 and epsilon, because N=A t^D-1 grows as t^D.
Thus every block is < N^epsilon for sufficiently large t,
uniformly over the finite index set. Each exact prime power
for p>L lies in a single block, by pairwise coprimality, and
is at most that block. For p<=L the entire prime power is the
fixed p^{v_p(L!)}. This proves the full-window prime-power
bound, not only a bound on the largest prime itself.

## 4. A logarithmically growing paid cutoff and a sparse count

For x>=2, the primorial P(x)=product_{p<=x} p satisfies P(x)<=16^x:
for integer m>=1, every prime m<p<=2m divides binomial(2m,m),
so P(2m)<=4^m P(m). Iterate at powers of two and use the least
power of two >=x. This is also the elementary coarse bound used
in the preceding finite-filter notes.

Given large T, let Y=floor(log T/(2 log 16)). Restrict t to the
integer interval [T/2,T] and to multiples of D P(Y), and also
of the fixed product of primes in S if desired (use the product
as a harmless common multiple). Then the modulus is <= Q sqrt(T),
where Q=D product_{p in S}p is fixed. The count of permitted t
is >= sqrt(T)/(2Q)-1. Every such endpoint has the previous
properties, and all p<=Y pay: p<=L by alignment, and p>L by
exclusion from the entire window. Each shifted individual test
also holds at these primes.

Take T=(X/A)^{1/D}, so N<=X. For sufficiently large T,
Y>=log(N)/(4D log 16), since log N <= log A+D log T and the
floor loss is bounded. Thus kappa=1/(4D log 16) works.
The endpoint map is injective for positive t, and the bound
on their number is >= c_0 X^{1/(2D)} for some c_0>0 for all
large X. Every member exceeds A(T/2)^D-1, so the large-height
conditions in sections 1–3 hold uniformly. The entire
fixed polynomial family has only O(X^{1/D}) endpoints, too
sparse to beat the previously proved small-prime failure
budget X^{sigma_L} merely by counting these endpoints
(D>=2 while sigma_L>=log_2((1+sqrt5)/2)>1/2).

## 5. What still fails in a naive carry argument

Even a cyclotomic block being prime is not a blanket payment
certificate. For any c,m>=1, suppose z=1+p^a q, where a,q>=1,
p is prime, and p > 2c(q+1)^m. Then N=c z^m-1 expands as
(c-1)+sum_{k=1}^m c binomial(m,k) q^k p^{ak}. All coefficients
are nonnegative integers < p/2, including the constant; the
occupied positions are distinct. This is an actual base-p
expansion whose doubling has zero carries, so V_p(N)=0.
But p divides N+1-c, so its window valuation is positive.
This proves a necessary exclusion for proposed polynomial
parameters. In particular the special case q=1 shows that
a whole large prime-power value of z-1 is bad (if it meets
the displayed coefficient-size inequality), not automatically
good. This is a conditional obstruction, not a claim that a
particular polynomial takes infinitely many prime values.

No sufficient all-prime carry criterion for the other blocks
was obtained. The fixed-polynomial family is not an application
of a prime-pattern theorem to independent affine factors;
the already reviewed affine-factor obstruction is untouched.
The restart condition is a carry-payment theorem controlling
prime divisors of the actual cyclotomic values, or a separate
joint governor count; smoothness and roughness alone cannot
be substituted for it. The exact R4.H2 is default-owned by w03,
and R3.H1 by w09; this is complementary research only, with
no transfer or exact-target development.

## Source and verification boundary

The CRT and cyclotomic factorization mechanism is adapted from
Antal Balog and Trevor D. Wooley, On strings of consecutive
integers with no large prime factors, J. Austral. Math. Soc.
64 (1998), 266–276, DOI 10.1017/S1446788700001750.
Author-hosted PDF:
https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf
Inspected PDF pages 1, 2, 4 and 5; in particular the construction
and root bound surrounding Lemma 2.2. The known smoothness
method is credited to them; the stronger alignment, complete
prime-power separation, growing paid cutoff and carry
obstruction are the explicit adaptations in this note. Original
priority has not been exhaustively assessed.

The earlier same-repository GENERAL_FINITE_PRIME_FILTER_SHARPNESS.md
and LINEAR_MODULUS_PRIME_FILTER_LOWER_BOUND.md at worker branch
f8b0828a65f6183027a4917900bb64fa4533e8e2 provide the low-digit
and primorial arguments, respectively. Unlike those failing
small-prime families, this one satisfies the actual R4
alignment, and deliberately makes no failure claim at any
small prime.

The companion diagnostic uses exact integers to check a small
model of the construction. It is an author-run computation,
not independent review, Lean verification, or a width-19
success. No compiler or official checker was invoked.
