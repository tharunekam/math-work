# A factor-free finite-bound route for the remaining 7321 case

Status: a mathematical proof plan under independent review. No new Lean
theorem, forest partition, or squarefree gap has been accepted yet. This
file does not claim completion of H1. The existing frozen q7841 candidates
and the q7321 factor searches are unchanged.

## Exact goal and notation

The claimed H1 asks for one finite A bounding m = padicValNat 2 n; it does
not require proving that all of its hypotheses are inconsistent. This
route aims to prove m <= d, where d = 2*7321 = 14642, for the remaining
case. All other cases may retain their existing proofs by contradiction.

Work after the canonical setup, with a finite set P of odd primes not
containing 5 and the exact natural-number balance

    (2^m+1) * 626 * product_(p in P) (p+1)
      = 2^(m+1) * 625 * product_(p in P) p.

Write N_j = 2^j+1 and rho(T) = product_(p in T) (p+1)/p. We have d | m,
m/d odd, m >= d, and, if m != d, m >= 3*d. These follow from 7321 | m,
m % 4 = 2, and 7321 odd. In particular N_d | N_m.

The fixed coefficient forest is

    Z = {313,157,79},
    626 = 2*313,
    313+1 = 2*157, 157+1 = 2*79, 79+1 = 2^4*5.

Thus Z is contained in P, its successor product has 2-demand 6 and
5-demand 1, and

    rho(Z) = 320/313,
    (626/625)*rho(Z) = 128/125.

The canonical facts give closure under odd successor factors other than
5, a unique incoming source for every prime in P, and no square of such
a prime in any source. A source includes N_m, the coefficient 626, and
every p+1. These facts are essential; merely assuming ordinary successor
closure is insufficient for the partition below.

## The finite forest that needs to be constructed

Let F be the reachability closure **inside P** of all non5 prime divisors
of N_d, following edges p -> c for odd prime c != 5 dividing p+1. Since
P is finite and each child is smaller than its parent, F is finite. Each
member has exactly one incoming source, either N_d or an earlier vertex
of F. The canonical square-exclusion fact makes every non5 prime factor
of N_d simple. The exact arithmetic N_d % 25 = 5 gives a single seed
factor 5. In particular N_d/5 > 1 and F is nonempty.

The forest Z has its incoming source in 626. Uniqueness of incoming
sources must prove F disjoint from Z; it is not a numerical assumption.
Set R = P \ (Z union F), and S = N_m/N_d.

Every odd prime c != 5 demanded by an R-member must be in R. Indeed, a
member of F or Z already has an incoming source in its own forest, so a
second source from R would violate uniqueness. Likewise, no prime of F
or Z may occur in the residual seed S. Formalizing these assertions and
the cancellations is an outstanding proof task.

## Exact identities and demand budgets

Let

    B = sum_(p in F) v_2(p+1),
    gamma = 1 + sum_(p in F) v_5(p+1).

The initial 1 in gamma is the single factor 5 of N_d. Unique incoming
sources and prime factorization give the exact natural-number identity

    N_d * product_(p in F)(p+1)
      = 2^B * 5^gamma * product_(p in F)p,                 (F)

and hence N_d*rho(F) = 2^B*5^gamma.

The full balance has total 5-demand 4, and Z consumes one. Therefore
1 <= gamma <= 3. The full 2-demand among successors is m, and Z consumes
6, so B <= m-6. Cancellation of (F) and the exact Z identities gives

    S*rho(R) = 2^(m-B-6)*5^(3-gamma).                     (R)

Here 3-gamma includes every remaining factor 5, from S as well as from
the successors of R. This argument does **not** need to assume S is
coprime to 5. In the gamma=2 case it gives at most one successor demand
of 5 in R; in the gamma=3 case it gives none.

Because F is nonempty, rho(F)>1. Since rho(R)>=1, the exact balance and
the Z factor give

    1 < rho(F) <= (125/64)/(1+2^(-m)) < 125/64.

For d=14642, these inequalities and (F) force, case by case,

| gamma | B | rho(F) | rho(R) |
|---|---|---|---|
| 1 | d-2 | (5/4)/(1+2^(-d)) | (25/16)*t |
| 2 | d-4 | (25/16)/(1+2^(-d)) | (5/4)*t |
| 3 | d-6 | (125/64)/(1+2^(-d)) | t |

where t = (1+2^(-d))/(1+2^(-m)). To verify the enumeration, a value of B
one lower makes rho(F)<1, and a value one higher makes rho(F)>125/64;
monotonicity of powers of 2 excludes all other integers. The table is
an exact identity, not an asymptotic approximation.

## gamma = 1: reduction to canonical Graham

Here rho(F)<5/4<4/3, so 3 is not in F. Also F has no successor demand of
5, since the seed already accounts for gamma=1. Define T=F union {3,5}.
The sets are disjoint, every odd demanded prime belongs to T, and no odd
prime is demanded twice. The new edges are just 5 -> 3, followed by
3+1=4. In particular

    rho(T) = (8/5)*rho(F) = 2^(d+1)/(2^d+1).

Consequently n0 = 2^d * product_(p in T)p is an actual unitary perfect
number with squarefree odd part and v_2(n0)=d. The canonical theorem
`two_adic_le_nine_of_sparse_nonsimple` in the ancestor
`Erdos1052.erdos_1052.R1.H2.R1.lean`, specialized to N empty, gives d<=9.
This contradicts d=14642. Construction of n0 and its exact signature
remains to be formalized; no external classification theorem is needed
for this case.

## gamma = 2: the remaining squarefree gap gate

Assume m>d, hence m>=3d. Then 1<t<1+2^(-d), so

    5/4 < rho(R) < (5/4)*(1+2^(-d)) < 4/3.

Thus 3 is not in R. As before, T=R union {3,5} is a closed squarefree
configuration: R is closed away from 5; its total successor demand of
5 is at most one; no R-member demands 3; and adding 5 introduces the
single demand of 3. Its exact abundance is

    rho(T) = 2*t,
    0 < rho(T)-2 < 2^(1-d).                              (G)

This T is **not** asserted to be a unitary perfect number: its abundance
is above 2. The necessary external result is a positive *upper-side gap*
for every finite closed squarefree configuration satisfying exactly
these closure and at-most-once demand conditions. Hargrave's primary
statement describes such a theorem, with gap about 2^(-31.63), but its
full Lean hypotheses and proof dependencies must be inspected before
using it. The already available Graham theorem alone does not establish
this upper-side gap.

The case m=d is incompatible with gamma=2: the residual seed S=1 has
R empty by the no-extra-root forest partition, so its 5-demand is zero,
whereas (R) would require 3-gamma=1. For the intended H1 bound, one can
instead accept m=d immediately and only prove contradiction when m>d.

## gamma = 3: a small-abundance Mersenne-tail contradiction

Again assume m>d, so m>=3d. The complement has no successor demand of 5
and is closed under **all** odd successor factors. Its exact abundance
is rho(R)=t>1. Since t<1+2^(-d), each p in R satisfies p>2^d: otherwise
(p+1)/p >= 1+2^(-d) would already exceed the full product.

Apply the existing path-bound argument with no exceptional primes. Its
leaves L are Mersenne primes p=2^e-1. For these leaves p>2^d gives
e>=d+1. But d+1=14643 is divisible by 3, so 7 divides 2^(d+1)-1; and
d+2=14644 is even, so 3 divides 2^(d+2)-1. Neither number is prime.
Therefore every leaf is at least 2^(d+3)-1. Distinct Mersenne leaves
satisfy the doubling separation needed by canonical `tail_bound`.

That theorem, with a=2^(d+3)-1, bounds the entire path product by

    rho(R) <= (a+1)/(a-3)
            = 2^(d+3)/(2^(d+3)-4).

Put x=2^d. Since m>=3d,

    t >= (1+1/x)/(1+1/x^3)
       = x^2/(x^2-x+1)
       > 2*x/(2*x-1)
       = 2^(d+3)/(2^(d+3)-4),

where the strict comparison reduces to x>2. This contradicts the tail
bound. All numerical comparisons are elementary; the finite-forest
partition and the adaptation of canonical path_bound to R remain to be
formalized.

## Scope and primary-source distinction

If the partition/cancellation lemmas and the gamma=2 upper gap are
proved with the exact hypotheses above, the three cases prove m<=14642
without a factor of N_d and without assuming every root of N_m has
order 4*7321. Only the selected divisor N_d is used to define F.

The primary source inspected so far is Mason Hargrave's snapshot v6,
Zenodo record 24734755, DOI 10.5281/zenodo.24734755, local
`hargrave-primary/STATEMENT.md`. Its section on Theorem A claims a Lean
proof of an upper and lower gap for closed squarefree configurations.
Its P4 theorem still assumes the independently computed 5^4 exponent
bound. This plan does not import that unformalized 5^4 bound. A generic
compactness theorem alone also does not close the problem: the source
states that a gap is equivalent to excluding an infinite exact limit
configuration, and does not supply that exclusion here without its
fixed-part computation.

Next work: independent review of (F), (R), and their closure assumptions;
inspect the exact squarefree upper-gap theorem and seek a manageable
specialization for the gamma=2 configuration. Until these gates are
closed, target_complete=false and official_checked=false.
