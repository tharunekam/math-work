# Finite prime payments and an obstruction in every arithmetic progression

## Status and exact scope

This is an ordinary mathematical proof, completed during recovery of the
`tharunekam/open-math-agents` research branches. It is not a newly compiled Lean
proof, an exact catalog submission, a proof of Erdős 396, or a novelty claim.
The independently checked boundary-carry identity below is reused from the
immutable repository checkpoint. This note supplies a complete finite-CRT
statement and proves that every arithmetic progression it produces still has
an explicit geometric subsequence of failures caused by a fixed unprescribed
prime. The proof uses Euler's theorem and a finite prime factorization; it
does not require Dirichlet's theorem on primes in progressions.

During preparation of this draft, the drafting subagent accessed only the
specified repository and performed no repository mutation, external claim,
submission, or communication to an outside recipient.

### Repository inputs

1. w06's original finite-prime construction and its explicitly unresolved
   global obligation:
   [REVIEW.md at 22fbf6cc7ca84c55611d67d75489ba2bc5c9b8dd](https://github.com/tharunekam/open-math-agents/blob/22fbf6cc7ca84c55611d67d75489ba2bc5c9b8dd/research/math-fleet/workers/w06/runs/20261130T022606Z/REVIEW.md).
   Git blob `05c797d2819aa73c74292a04a0e5ae62affb8f77`;
   SHA256 `5d96309467b7f9edb9aaf0ecbf0b3ca242922596fca164ff7697bec693807bb1`.
2. The complete boundary-carry identity, at w10 commit
   `c5d8bcb83f815fd6bb5e8e19ae830681c58f075d`:
   [BoundaryCarry.lean](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/BoundaryCarry.lean).
   SHA256 `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`.
   Declaration:
   `Research.Erdos396.BoundaryCarry.centralBinom_block_valuation`.
3. The prior independent compilation and original-statement guard:
   [independent-kernel-check.json](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry-review/independent-kernel-check.json)
   and [REVIEW.json](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry-review/REVIEW.json).
   These report an unchanged source, kernel exit code 0, and only
   `propext`, `Classical.choice`, `Quot.sound`, using Lean 4.33.1 and Mathlib
   `0df444a360eaa60ab8c11dca51a86af692955474`. They are historical verification
   evidence; no fresh compiler invocation is asserted here.

## Notation and the reusable identity

For a prime p and positive integer x, let nu_p(x) be its p-adic valuation.
For n >= 0, write

    V_p(n) = nu_p(binomial(2n,n)).

For integers L >= 1 and n >= L, write

    W_L(n) = n(n-1)...(n-L+1).

All factors of W_L(n) are positive. This is `n.descFactorial L` in the
repository's Lean notation.

The checked boundary-carry identity states, for every prime p and natural
e, q, j with j < p^e,

    V_p(p^e q+j)
      = V_p(j)+V_p(q)+floor(2j/p^e) nu_p(2q+1).                 (BC)

It includes p=2, e=0, q=0 and an incoming carry. Every summand on the right
is nonnegative. In particular, V_p(p^e q+j) >= V_p(q).

## Lemma 1: a uniformly payable residue

Let p be any prime, e >= 1, and 0 <= j < p. Put P=p^e. If a nonnegative
integer n satisfies n>j and

    n == j-P (mod P^2),                                      (1)

then

    nu_p(n-j)=e,       V_p(n)>=e.                             (2)

The congruence is an integer congruence. Equivalently one may use its
canonical nonnegative residue j-P modulo P^2.

### Proof

Equation (1) gives n-j=Pq, where q is a positive integer satisfying
q == -1 (mod P). Consequently p does not divide q, and nu_p(n-j)=e.
Since j<p<=P, (BC) applies to n=Pq+j and yields V_p(n)>=V_p(q).

Write q=Pu+(P-1), with u>=0. A second use of (BC) gives

    V_p(q)>=V_p(P-1)=e.                                      (3)

For completeness, the last equality follows directly from Legendre's
factorial valuation formula. For 1<=h<=e, the contribution to
V_p(P-1) is

    floor((2P-2)/p^h)-2 floor((P-1)/p^h)
      = (2p^(e-h)-1)-2(p^(e-h)-1)=1.

For h>e, both floors are zero, since
2P-2 < 2P <= p^(e+1) <= p^h. There are exactly e nonzero contributions.
This argument also covers p=2 and e=1. Together with (3), it proves (2).

This residue has a useful simple form: choose the quotient q with e final
base-p digits equal to p-1. It does not require p odd or division by 2.
The original w06 half-residue construction uses smaller moduli in some
cases; the uniform modulus P^2 here is selected for a short universal
statement and proof, not for optimality.

## Theorem 2: complete finite-CRT payment statement

Let L and M be positive integers, and let a be any integer. Let S_pay and
S_avoid be disjoint finite sets of primes. Assume, for every prime p in
their union,

    p>L and gcd(p,M)=1.

For each p in S_pay, prescribe an integer exponent e_p>=1 and an offset
j_p with 0<=j_p<L. Define the positive integer

    T = M * product_{p in S_pay} p^(2e_p)
          * product_{p in S_avoid} p.

There exists a unique A with 0<=A<T satisfying all the congruences

    A == a                       (mod M),
    A == j_p-p^e_p               (mod p^(2e_p))  for p in S_pay,
    A == -1                      (mod p)          for p in S_avoid.       (4)

For every t>=0 such that n=A+Tt>=L, all the following hold simultaneously:

    n == a (mod M);
    nu_p(n-j_p)=nu_p(W_L(n))=e_p <= V_p(n)       (p in S_pay);
    nu_p(W_L(n))=0                              (p in S_avoid).          (5)

In particular there are arbitrarily large n satisfying (5).
The theorem includes empty sets, M=1, L=1, and the possible selected prime
p=2 when L=1. It permits repeated offsets for different primes.

### Proof

The moduli in (4) are pairwise coprime: the selected primes are distinct,
the paid and avoided sets are disjoint, and each is coprime to M. The
finite Chinese remainder theorem gives the unique class modulo their
product T and hence its representative A. All n=A+Tt preserve (4).
The assertion about arbitrarily large representatives follows from T>0.

Take p in S_pay. Because n>=L>j_p and j_p<L<p, Lemma 1 proves
nu_p(n-j_p)=e_p and V_p(n)>=e_p. For a different offset i in [0,L),

    n-i == j_p-i (mod p),

where 0<abs(j_p-i)<p. Thus p does not divide n-i. Additivity of valuations
over the positive factors of W_L(n) now gives nu_p(W_L(n))=e_p.

For p in S_avoid, any i in [0,L) satisfies

    n-i == -(i+1) (mod p),

and 1<=i+1<=L<p. None of the factors is divisible by p, so its product has
p-adic valuation zero. This proves every assertion in (5).

### Application to the recorded alignment modulus

If every prime divisor of M is at most L, every prime p>L is automatically
coprime to M. Taking a=-1 recovers the alignment n+1 == 0 (mod M) from
the w06 R4 discussion. Thus any finite prescribed set of large-prime
payments and avoidances is compatible with that alignment. No statement
about unselected primes follows from this theorem alone.

## Theorem 3: a constructive obstruction in every arithmetic progression

Let L>=1, M>=1 and a>=0 be integers. Let F be any finite set of primes.
Set r=a if a>0, and r=M if a=0; set T=phi(M). There exists a prime p with

    p>max(2r,L),       gcd(p,M)=1,       p not in F,

and every such prime has the following property. The strictly increasing
sequence

    n_k = r*p^(T*k),            k=0,1,2,...

satisfies n_k==a (mod M), n_k>=a and V_p(n_k)=0 for every k>=0.
For every k>=1, it also satisfies n_k>L and

    nu_p(W_L(n_k)) = T*k > 0 = V_p(n_k).                       (6)

Thus every k>=1 gives a divisibility failure, and the valuation deficit
increases without bound while p remains fixed. For any bound B>=0,
k>=max(1,B) is a sufficient explicit condition for n_k>=max(B,L,a).
Each n_k is an actual member a+Mt with t>=0, not just a member of a
two-sided congruence class.

### Proof

Define the positive representative

    r = a if a>0, and r=M if a=0.

In either case r>=1, r>=a and r==a (mod M). Put H=max(2r,L) and form the
positive integer

    C = M * H! * product_{q in F} q.

Choose any prime divisor p of C+1. Such a prime exists since C+1>=2.
A prime dividing C cannot divide C+1. It follows that p does not divide
M, that p is not in F, and that p>H: if p<=H then p divides H! and hence
C. Therefore gcd(p,M)=1. This proves existence of the required prime by
finite factorization alone. Any prime with these same three properties
can be used, so concrete examples can select a smaller prime by trial
division instead of factoring the large integer C+1.

Let T=phi(M). This is positive for every M>=1, including phi(1)=1.
Euler's theorem gives the congruence

    p^T == 1 (mod M).

This is a congruence, not an assertion that the canonical remainder is
literally 1; it is valid when M=1. Raising it to the k-th power and
multiplying by r proves n_k==a (mod M) for every k. Also n_k>=r>=a.

Use (BC) with block exponent T*k, quotient r and remainder 0. Its only
remainder hypothesis is 0<p^(T*k), which always holds. As V_p(0)=0 and
floor(0/p^(T*k))=0, it gives

    V_p(n_k)=V_p(r)=0.                                       (7)

Here V_p(r)=0 because 2r<p: neither (2r)! nor r! contains a factor p.
Also nu_p(r)=0 since r<p, so valuation additivity gives nu_p(n_k)=T*k.
When k>=1, n_k>=p>L and p divides n_k. For 1<=i<L<p,
n_k-i==-i (mod p) is nonzero. All window factors are positive, and the
only p-divisible factor is n_k itself. This proves (6).

Since p>=2, r>=1 and T>=1, we have n_k>=2^k>=k+1. Thus
k>=max(1,B) ensures n_k>=B as well. Finally,
n_(k+1)=p^T*n_k with p^T>=2 and n_k>0, so the sequence is strictly
increasing and unbounded. Its valuation deficit is exactly T*k, increasing
by T at each step. This completes the proof.

The only general arithmetic inputs beyond (BC) are existence of a prime
factor of an integer >=2, Euler's theorem, elementary valuation
additivity, and the elementary exponential bound 2^k>=k+1. No theorem on
the distribution of primes in arithmetic progressions is needed.

### A version using any convenient prime coprime to the period

The large-prime choice above gives the clean conclusion V_p(n_k)=0 from
the first positive exponent. For a more efficient numerical construction,
any prime p coprime to M may be used, even p=2 or a prime dividing r.
With the same r,T,n_k, (BC) still gives

    V_p(n_k)=V_p(r),        nu_p(n_k)=nu_p(r)+T*k.

Since n_k is a factor of W_L(n_k) when n_k>=L, every
k>=max(V_p(r)+1,L,B) gives a divisibility failure with n_k>=B. Exact
equality for the window valuation is not asserted here if p<=L; other
window factors may also be divisible by p. If a prime must additionally
avoid a finite set F, any prime divisor of M*product(F)+1 is adequate
for this weaker version.

### Strength relative to the existing note

The original w06 discussion considered only prime n in the alignment
class n==-1 (mod M). Theorem 3 handles every congruence class, including
classes with fixed common factors with M and a=0. It still applies when
a CRT construction fixes a small prime factor of n, or fixes prime
factors of every factor in the window. It also replaces a Dirichlet
infinitude argument with a constructive geometric sequence and an
unbounded valuation deficit at one fixed fresh prime.

## Corollary 4: finite local feasibility coexists with infinitely many failures

Fix any data in Theorem 2, and its constructed class A modulo T. For every
finite set F of primes, there is a fixed prime p outside
F union S_pay union S_avoid and a strictly increasing geometric sequence
of members of the class such that, for every sufficiently large member n,
all prescribed payments and avoidances in (5) hold, but

    nu_p(W_L(n)) > 0 = V_p(n),

with an unbounded deficit along that sequence. Apply Theorem 3 to the
progression A modulo T, using the enlarged finite excluded set. Theorem 2
holds for every sufficiently large member of that progression, so all its
local conclusions remain true at these bad endpoints. Indeed, because
all selected primes already divide T, choosing p coprime to T by the
construction automatically excludes them.

This shows that even the conclusion "every endpoint of this finite-CRT
class pays all primes" is false for every choice of finite prescription.
It does not show that the class contains no globally successful endpoint,
nor that the set of all successful endpoints is finite. An argument for
one global witness may use congruences together with additional control
of the remaining factors; Theorem 3 rules out the arithmetic progression
condition by itself as a sufficient certificate.

## Exact relationship to the unresolved target

The recorded w06 target context is
`Erdos396.erdos_396.R1.H2.R1.H3`; its R4.H2 obligation asks for one aligned
endpoint whose required payments hold simultaneously for all relevant
primes, under the predecessor-witness hypothesis. Theorems 2 and 3 neither
use that predecessor hypothesis nor discharge this global existential
statement. They establish a precise local feasibility result and a
limitation of a proposed construction strategy.

No conclusion about exact target eligibility, current external claims,
upstream acceptance, catalog closure, or mathematical novelty is made.
The concrete Lean work left by this note is:

1. Formalize `V_p(p^e-1)=e` (or the equivalent finite carry count), then
   specialize the existing checked identity to obtain Lemma 1.
2. Package the finite CRT witness with exact exponent and window-uniqueness
   conclusions, carefully using integer congruence for j-p^e.
3. Select a prime factor of M*(max(2r,L))!*product(F)+1, apply Euler's
   theorem modulo M, and specialize (BC) at remainder zero to prove the
   explicit geometric-sequence obstruction. No prime-in-AP theorem is
   needed.
4. Have an independent reviewer check the exact statement and compile the
   frozen source with an original-statement guard before describing any
   of these new results as Lean-checked.

## Diagnostic computation

`finite_crt_ap_audit.py` checks the stated residues, exact exponents,
central-binomial valuations and finite examples of the progression
obstruction, including p=2, a=0, modulus 1 and empty selected sets.
It uses exact integer arithmetic. Such finite checks are debugging evidence
only; the proofs above establish the quantified results.
