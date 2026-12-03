# A power-size paid-prime cutoff on the aligned polynomial family

Ordinary complementary mathematical research, following the aligned
cyclotomic construction in the immediately preceding same-repository
commit c56d0479fa353bbaae6d0deae1842bcb26d0c862.
That construction supplies a common endpoint polynomial, exact R4
alignment, arbitrary small whole-window prime powers and arbitrarily
many distinct primes in each normalized factor. Its deterministic
growing cutoff was logarithmic in endpoint height.

Here a direct polynomial-parameter count gives a power-size cutoff
for a positive proportion of parameters, without any extra growing
CRT modulus. It does not supply full governor runs or solve R4.H2.

## Theorem

Fix L>=19, epsilon>0, and K>=1, and choose A,D from the preceding
construction with its admissible R4 exponent s. Fix a positive integer
Q divisible by D, all primes <=2L, and every prime in any prescribed
fixed finite filter. Write

    B=A Q^D,  N(u)=B u^D-1,  W(u)=product_{c=1}^L(B u^D-c).

For all sufficiently large u, the preceding cyclotomic decomposition
applies, since t=Qu. There exist delta>0 and eta>0, fixed independently
of height, for which the following statements hold:

* For every sufficiently large integer U, at least U/2 of the
  parameters 1<=u<=U have every prime p<=U^delta paid at N(u), namely
  v_p(W(u)) <= v_p(C(N(u))). The same holds for the individual
  shifted governor tests at these primes. Finite initial parameters
  below the valid window height may be discarded by reducing delta
  sufficiently as in the proof.
* At least a fixed positive multiple of X^(1/D) distinct endpoints
  N<=X satisfy actual R4 alignment, every entire prime power in
  W_L(N) < N^epsilon, at least K distinct primes per normalized
  term, and all window/individual shifted tests for p<=N^eta.
  In particular eta=delta/(2D) is permissible.
* The bound still does not pay primes larger than the cutoff.
  It is a positive proportion within the sparse polynomial
  family, not positive density among all integers.

As usual C(n)=binomial(2n,n). All constants may depend on the
fixed width, polynomial degree, and chosen construction; the
uniform bound in Section 3 has no dependence on A or Q.

## 1. A uniform fiber bound modulo prime powers

Let p>2L and p not divide B D. For every integer k>=1 and residue
r mod p^k for which r+1 is a p-unit, the congruence

    B u^D-1 = r mod p^k

has at most D distinct solution classes u mod p^k.
Indeed all solutions are p-units. Over F_p there are at most D
roots of the nonzero degree-D polynomial B X^D-(r+1).
Each root is simple, since its derivative is B D X^{D-1}.
For a solution x mod p^j, write a lift as x+h p^j,
0<=h<p. Binomial expansion modulo p^{j+1} gives

    B(x+h p^j)^D-1
    = Bx^D-1 + B D x^{D-1} h p^j mod p^{j+1}.

Since the derivative is invertible, there is at most one
choice of h lifting to a specified r mod p^{j+1}.
Induction proves the uniform bound. This only uses
unit-target fibers; the statement is false in general
if that restriction is dropped.

For integer U>=1 and p^k<=U, each such solution class occurs
among 1<=u<=U at most U/p^k+1 <= 2U/p^k times.
Consequently each allowable residue r of N has multiplicity
at most 2D U/p^k in that parameter interval.

## 2. A quantitative per-prime failure count

Retain p>2L, p not dividing B D, and choose
k=floor(log U/log p)>=1 (so p<=U). Since p>L, at most one
term N+1-c, 1<=c<=L, is divisible by p. If that term has
valuation e>=1, then v_p(W)=e. A failure has V_p(N)<e.

First count e>=k: N=c-1 mod p^k. The target residue plus one
is c, a p-unit. Summing the preceding fiber bound over c
gives at most 2DL U/p^k such parameters.

For e=1,...,k-1, write the bottom e digits of N as the fixed
residue c-1. Among the other k-e digits, every digit
at least (p+1)/2 guarantees an outgoing carry in doubling
N, independently of the incoming carry. Write H for the
number of those digits. Then failure requires H<e.
Let h=(p-1)/2; a digit has h high choices and p-h low choices.
A weighted finite count gives

    # {high blocks with H<e}
       <= 2^e sum_blocks 2^{-H}
       = 2^e (p-h/2)^{k-e}
       <= 2^e (4p/5)^{k-e}.

The last inequality follows from p>=5. This deliberately
overcounts by including all residues divisible by p^e even
when their actual valuation exceeds e. Every true failure
with that exact e is still covered. The unit condition for
the fiber bound holds throughout, because r+1=c mod p.

Multiplying by the maximum fiber size and summing gives

    Bad_p(U) <= 2DL U [p^{-k} +
                  sum_{e=1}^{k-1} p^{-e} 2^e (4/5)^{k-e}].

The sum is at most (4/5)^k times the infinite geometric
sum with ratio 5/(2p)<=1/2, hence at most
(4/5)^k (5/p). Also p^{-k} <= (4/5)^k (5/(4p)),
since p>=5 and k>=1. Therefore

    Bad_p(U) <= 13 D L U (4/5)^k / p.                 (1)

The only other possible primes are already controlled:
p<=L by the exact alignment and Catalan identity; primes
L<p<=2L and primes p>L dividing B D are absent from the
whole window. Indeed B has no prime factors outside A,Q,
Q is divisible by D and all primes <=2L, and B=0 mod p
makes B u^D-c=-c nonzero mod p for p>L.

## 3. Sum over all primes up to a power of the parameter

Put a=log(5/4)>0. For 0<delta<=1 and p<=U^delta, the
integer floor in k gives

    (4/5)^k <= (5/4) exp(-a log U/log p).

Group such primes into intervals

    U^{delta/2^{j+1}} < p <= U^{delta/2^j},   j=0,1,2,...

Each interval has the form (x,x^2]. There is an absolute
constant C_1 such that sum_{x<p<=x^2} 1/p <= C_1
for every real x>=1. For x>=2 this follows immediately
from Mertens' reciprocal-prime theorem (the difference
of the main terms is log 2 and the errors are bounded).
For 1<=x<2, at most the primes 2,3 contribute. This is
the only prime-distribution input in the estimate.
The upper bound also follows from the elementary
Chebyshev prime-counting bound and partial summation.

For every p in interval j the exponential is at most
exp(-a 2^j/delta). Summing (1), with a union bound that
does not assume any cross-prime independence, yields

    # bad at any p<=U^delta
       <= (65/4) C_1 D L U sum_{j>=0} exp(-a 2^j/delta)
       <= (325/4) C_1 D L U exp(-a/delta).            (2)

The last inequality uses 2^j>=j+1 and
1-exp(-a/delta)>=1-exp(-a)=1/5 for delta<=1.
The constants here are explicit apart from the absolute
reciprocal-prime interval bound. They are independent of
A,Q and U.

Choose fixed delta so small that
(325/4) C_1 D L exp(-a/delta) < 1/4.
Such a delta exists for every fixed D,L. For all sufficiently
large U, at least 3U/4 parameters have no failure at any
prime <=U^delta; discarding the finitely many small u where
the preceding size/height properties were not yet guaranteed
leaves at least U/2. This is a uniform-in-U statement, not a
limit exchange between a fixed cutoff and all primes.

## 4. Individual shifted tests and endpoint-height conversion

For p>2L, if p divides m=N+1-c, then V_p(N)=V_p(m).
For every p^j the residue of m is a multiple of p; adding
c-1 (which is less than p) cannot cross a p^j boundary.
The same holds for 2m when adding 2(c-1)<p. Therefore both
floor terms in Legendre's carry formula remain unchanged
at every j. This proves the valuation equality directly.
Payment of the full window at such p pays the unique
divisible shifted term as well. If p does not divide a
shifted term, that test is trivial. Primes <=L have the
explicit low-digit certificates from the preceding note,
and primes between L and 2L are absent by Q. Thus every
shifted individual test at p<=U^delta holds for the retained
parameters.

Take U=floor((X/B)^(1/D)). Then N(u)<=X for u<=U,
and N(u)<=B U^D<=U^{2D} for large U because B is fixed.
For eta=delta/(2D), N(u)^eta<=U^delta.
The endpoints are distinct, and the number of retained
parameters is at least U/2, which is bounded below by
a positive constant times X^(1/D) for all large X.
This proves the theorem.

## 5. Exact remaining range and limitations

The actual normalized factors have cyclotomic block degrees
D phi(d)/m_c in the parameter u, for d|m_c, as in the
preceding note. Let H=max_c D phi(m_c)/m_c. This is a
positive integer. For fixed coefficients, every large prime
power in the window is O(U^H). The proved paid cutoff is
only U^delta, with delta chosen small depending on D,L.
Thus the remaining search is concentrated at prime divisors
of those explicit blocks in (U^delta, O(U^H)].

This does not close by choosing epsilon smaller in the
cyclotomic construction: D changes, and the actual nonconstant
block degrees are integers >=1, while the proof needs
delta<=1 and in practice much smaller. There is no proved
uniform carry estimate in this residual range. Nor can the
X^(1/D) sparse family count by itself exceed the already
proved unrestricted failure exponent sigma_L>1/2.

The source argument is a direct adaptation of the principle
of separating small and large primes in Ford–Konyagin,
Divisibility of the central binomial coefficient,
Trans. AMS 374 (2021), 923–953,
https://arxiv.org/abs/1909.03903,
whose single-index result and small-prime estimate were
already documented in GOVERNOR_RUN_INPUT.md. We do not
invoke their single-index theorem for joint shifts or
polynomial parameters. The new proof above derives its own
simple-root fiber bound, conditional low-digit count, and
prime union bound for the actual parameter polynomial.

No claim of original priority is made. This is an ordinary
proof awaiting independent mathematical review; no Lean
compilation, official checker or exact catalog acceptance
was obtained. The accompanying exact-integer diagnostic is
author-run only and tests a toy polynomial family, not
width19. The next input is a genuine estimate of residual
large-prime failures in these polynomial values, or a
different constructive route producing a fully paid window.
