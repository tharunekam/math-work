# A complete large-prime payment criterion using balanced semiprimes

This note proves an explicit sufficient condition for every remaining
large-prime payment in an aligned window. The condition leaves a precise
simultaneous factorization problem. It does not assert that the required
endpoints exist for width nineteen, and it is not a catalog closure or a
Lean compilation claim.

Write `C(N)=binomial(2N,N)`, `V_p(N)=v_p(C(N))`, and

\[
W_L(N)=\prod_{j=0}^{L-1}(N-j),\qquad N\ge L\ge1.
\]

## 1. The sufficient condition, with all quantifiers

Suppose the following hold for the same endpoint `N`.

1. Every small prime is paid:
   `v_p(W_L(N))≤V_p(N)` for each prime `p≤L`.
2. For every integer `c` with `1≤c≤L`, there are distinct primes
   `p_c<q_c`, both greater than `L`, such that

   \[
   N+1-c=c\,p_cq_c.
   \tag{1}
   \]

3. Writing `t_c=q_c−p_c`, the strict integer inequalities

   \[
   (2c-1)t_c<p_c<2ct_c
   \tag{2}
   \]

   hold for every `c`.

**Theorem.** Under these three hypotheses,

\[
W_L(N)\mid C(N).
\tag{3}
\]

The ratio form of (2) is

\[
1+\frac1{2c}<\frac{q_c}{p_c}<1+\frac1{2c-1}.
\tag{4}
\]

It is enough to prove one carry for each of the two primes in every pair.
There is no assumption that these primes exceed `2(L−1)`.

### Local proof at the smaller prime

Fix `c`, abbreviate `p=p_c`, `q=q_c`, and `t=q−p`. From (2),

\[
\frac p2<ct<p.
\tag{5}
\]

The upper bound follows from `(2c−1)t<p` and `c≤2c−1`; strictness also
holds for `c=1`. Now

\[
cq=cp+ct,
\]

so the base-`p` units digit of `cq` is `ct`, which exceeds `p/2`.
Doubling `cq` therefore creates a carry, giving `V_p(cq)≥1`.

Put `j=c−1`. Since `j<L<p`, the checked boundary identity for
`N=p(cq)+j` gives

\[
V_p(N)=V_p(j)+V_p(cq)
 +\left\lfloor\frac{2j}{p}\right\rfloor v_p(2cq+1)
 \ge V_p(cq)\ge1.
\tag{6}
\]

The additional terms are nonnegative; no low-offset vanishing assumption
is needed.

### Local proof at the larger prime

Use

\[
cp=(c-1)q+R,\qquad R=p-(c-1)t.
\]

The inequalities in (2) imply

\[
2R-q=p-(2c-1)t>0,
\]

while `R≤p<q`. Thus `q/2<R<q`, and `R` is the base-`q` units digit of
`cp`. It creates a carry under doubling, so `V_q(cp)≥1`.
Apply the boundary identity to `N=q(cp)+j`, with `j<q`, to obtain
`V_q(N)≥V_q(cp)≥1`.

### Why these carries pay the entire large-prime cost

The product representation (1) gives

\[
W_L(N)=L!\prod_{c=1}^{L}p_cq_c.
\tag{7}
\]

No prime above `L` divides `L!`. Within a pair the primes are distinct.
Across two different indices, a common prime would divide both window
terms and hence their nonzero difference, whose absolute value is less
than `L`; that is impossible for a prime greater than `L`.
Thus the `2L` primes displayed in (7) are all distinct, and each has
window cost exactly one. Equations (6) and its `q` counterpart pay them
all. Hypothesis 1 supplies the other primes, proving (3).

## 2. Specialization to the exact R4 route

The exact deep R4 source is
[`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean`](https://github.com/tharunekam/open-math-agents/blob/3b6b263ff8e2e361638a5e5ba920cb7989d174dc/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean),
Git blob `dc5d6dd8b3463f8d5600dea352d6ee35bd440c63`.
For `L=k+2≥19`, its admissible parameter `s` satisfies

\[
\lfloor\log_2(L+1)\rfloor\le s,\quad
s-1\le v_2(L!),\quad
L<2^{v_2(L!)-(s-1)},\quad 2^s-1\mid L!.
\tag{8}
\]

Its endpoint satisfies `N≥L` and

\[
M_{L,s}\mid N+1,\qquad
M_{L,s}=\frac{L!}{2^{s-1}}\prod_{L/2<p\le L}p.
\tag{9}
\]

These full hypotheses supply the small-prime payment premise in Section 1.
The weaker depth consequence

\[
Q_L\mid N+1,\qquad
Q_L=\prod_{p\le L}p^{\lfloor\log_p L\rfloor+1},
\]

supplies roughness and coprimality, but is not used as a substitute for the
R4 small-prime payment theorem. Dropping the Mersenne/logarithmic
admissibility conditions from (8) would require a new small-prime proof.

Under (8)–(9), set `r_c=(N+1)/c−1`. The previously reviewed normalization
gives `r_c≡−1 mod P_L`, `P_L=∏_{p≤L}p`, and pairwise coprimality of the
`r_c`. The additional condition needed here is the exact factorization

\[
r_c=p_cq_c
\]

with the two primes in corridor (4). This is sufficient to discharge
R4's remaining all-prime clause. It uses the minimum possible number of
distinct large primes: the separate obstruction already proved that any
fully paid aligned window must have at least two per normalized factor.
It does not prove that every successful aligned window must be semiprime
or satisfy this ratio condition.

The first few ratio corridors illustrate their dependence on `c`:

| Index `c` | Allowed ratio `q_c/p_c` |
|---:|---:|
| 1 | `(3/2, 2)` |
| 2 | `(5/4, 4/3)` |
| 3 | `(7/6, 6/5)` |
| 19 | `(39/38, 38/37)` |

Their widths are exactly `1/(2c(2c−1))`. A common ratio corridor for all
indices would not implement this certificate; the intervals already
separate at `c=1` and `c=2`.

For `c=1`, the ratio interval is the known Pomerance semiprime construction.
See Carl Pomerance, [*Divisors of the middle binomial coefficient*](https://math.dartmouth.edu/~carlp/amm2015.pdf),
the construction on printed page 642. The result here is its explicit
coefficient-`c` carry calculation and simultaneous-window sufficiency;
the width-one construction is not claimed as new progress or a new result.

## 3. The exact missing joint input

Fix an admissible modulus `M=M_{L,s}`. It is divisible by every `c≤L`, so
write `N+1=Mu`. The condition becomes one integer `u` for which every one
of the `L` linear values

\[
\frac Mc u-1,\qquad c=1,\ldots,L,
\tag{10}
\]

is a product of two distinct primes in its index-dependent corridor (4).
All requirements concern the same `u`.

This note proves the implication from (10) to the target divisibility. It
does not prove a lower bound, infinitude, or even one common witness for
the width-nineteen system. The proved density of individual governors and
the fixed-small-prime density theorem do not supply this joint
factorization assertion.

Choosing a fixed smaller prime for each factor and applying CRT is not
enough: along the resulting unbounded progression the corresponding
quotient prime would grow while the chosen prime remains fixed, leaving
the bounded ratio interval (4). A useful construction or counting theorem
must let both prime factors grow with the endpoint while maintaining
their common linear-value constraint.

The next section rules out a particularly simple way to seek those
simultaneous factorizations, even before asking whether the factors are
prime.

## 4. A quadratic endpoint cannot provide all the affine factor pairs

**Algebraic obstruction.** Let `F(X)=A X²+B X+C` with rational coefficients
and `A≠0`. There cannot be rational affine factorizations of all four
polynomials `F(X)−c`, `c=1,2,3,4`.

Indeed, a degree-two polynomial splits over the rationals exactly when its
discriminant is a rational square. The four discriminants would be

\[
D+4A,\quad D+8A,\quad D+12A,\quad D+16A,
\qquad D=B^2-4AC.
\tag{11}
\]

These are four rational squares in an arithmetic progression with
nonzero common difference `4A`. Clearing a common denominator of their
square roots yields four distinct integer squares in arithmetic
progression, contradicting Fermat's four-squares theorem.

The classical theorem is explicitly stated in Andrew Granville,
[*Squares in arithmetic progressions and infinitely many primes*](https://dms.umontreal.ca/~andrew/PDF/MonthlyNotePrimesVanDerW.pdf),
page 1. Keith Conrad's
[*Arithmetic progressions of four squares*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/4squarearithprog.pdf)
discusses the elliptic-curve formulation; its Theorem 3.4 explicitly
qualifies the final numerical L-value step. We use the classical theorem
as stated by Granville, rather than that numerical calculation. The
deduction (11) is the elementary application needed here; no formal
implementation of the classical theorem is claimed.

Consequently, at any width `L≥4`, a common quadratic endpoint `N(X)+1=F(X)`
cannot make each normalized factor `(F(X)−c)/c` a product of two rational
affine functions by polynomial identities. Multiplication by the nonzero
constant `c` does not affect rational splitting. This excludes a proposed
prime-tuples shortcut based on `2L` fixed affine prime factors: its
polynomial identities are already impossible. Requiring only infinitely
many parameter values for those same fixed affine identities would not
help, since a polynomial with infinitely many roots is identically zero.

This obstruction does not prohibit individual or infinitely many
semiprime values of irreducible polynomials, higher-degree factorizations,
nonpolynomial parametrizations, or isolated aligned endpoints. In
particular it does not contradict the sufficient criterion or prove the
R4 existential clause false.

## Verification boundary

All implications above are ordinary mathematical proofs. The carry input
is the checked same-repository boundary identity, source SHA256
`19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`.
The normalized-factor result and its independent review are recorded in
`R4_ALIGNMENT_OBSTRUCTION.md` (SHA256
`b760a2d45ecd18586f6d87b81f6ff64c0d891cc2c0b5fe575aa7d0959fd8f291`).
No numerical search or finite-prime feasibility result is promoted to an
all-prime existence theorem here.
