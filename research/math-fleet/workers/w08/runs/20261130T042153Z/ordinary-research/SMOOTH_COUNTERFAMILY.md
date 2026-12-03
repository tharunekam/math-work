# A finite-height obstruction to prime-power smoothness plus finite prime payment

## Result and scope

The previously checked boundary identity remains valid. The new ordinary
result below shows that **all** necessary square-root prime-power exclusions,
even combined with payment of an arbitrarily prescribed finite set of primes,
still do not suffice for endpoint selection. It gives explicit three-term
windows, a constructive CRT algorithm, a height bound, and an arbitrarily
large unpaid valuation deficit.

This is a method obstruction at width three. It is not a proof or disproof of
Erdős 396, does not construct a successful endpoint, and does not settle the
current propagation target at widths at least nineteen. It preserves payment
of selected primes; it does not preserve an arbitrary independently prescribed
alignment class or arbitrary exact appearance data. No mathematical novelty
claim or Lean compilation claim is made.

In particular, this family has n≡0 or 1 modulo five, so it cannot satisfy an
R4 alignment n≡−1 modulo a modulus divisible by five. It therefore does not
rule out an argument that additionally uses that full alignment. Its target
is the more general proposed sufficiency of finite-prime payments together
with every prime-power size test.

Write

\[
C(n)=\binom{2n}{n},\qquad W(n)=n(n-1)(n-2),\qquad
V_p(n)=v_p(C(n)).
\]

### Theorem

For every finite set S of primes, every prime P≥11 outside S, every integer
D≥1, and every threshold B≥0, there is an integer n>B, n≥3, such that:

1. For every prime ℓ, its entire exact prime power in W(n) obeys
   \(\ell^{2v_\ell(W(n))}<2n\).
2. Every selected prime is paid:
   \(v_\ell(W(n))\le V_\ell(n)\) for all ℓ∈S.
3. At P the deficit is at least D:
   \(v_P(W(n))\ge V_P(n)+D\).

In particular W(n) does not divide C(n). The first condition is stronger than
checking prime powers separately in the three window factors. Exponent zero
causes no issue: its prime power is one.

## Construction

Let

\[
M=2\cdot9\cdot125\prod_{\substack{\ell\in S\\\ell\ge7}}\ell.
\]

Choose the CRT residue b modulo M determined by

\[
b\equiv1\pmod2,\quad b\equiv1\pmod9,\quad
b\equiv76\pmod{125},\quad
b\equiv1\pmod\ell\quad(\ell\in S,\ \ell\ge7).
\]

These moduli are pairwise coprime, and b is a unit modulo M. Since P∤M, choose
r with

\[
u=P^r>\max(B,40P^D M).
\]

Put H=P^D M. CRT gives one residue v₀ modulo H satisfying

\[
v_0\equiv1\pmod{P^D},\qquad uv_0\equiv b\pmod M.
\]

Set a=⌊5u/8⌋ and choose

\[
v=a+1+\bigl((v_0-a-1)\bmod H\bigr).
\]

Then v retains both congruences and

\[
\frac58u<v\le a+H\le\frac58u+H<\frac7{10}u.
\tag{1}
\]

The last step uses H<u/40<3u/40. Also v is odd and coprime to u. Define

\[
x=uv,\qquad n=4x^4+1.
\]

Here x≥4, n>B, and r>D. The latter follows from P^r>40P^D M.

## Every prime-power size exclusion passes

The complete window has the following factorization into seven positive,
pairwise coprime blocks:

\[
\begin{aligned}
n&=(2x^2-2x+1)(2x^2+2x+1),\\
n-1&=4u^4v^4,\\
n-2&=(2x^2-1)(2x^2+1).
\end{aligned}
\tag{2}
\]

Within the first pair, a common divisor divides 4x, while each factor is odd
and coprime to x, so the gcd is one. The last pair has difference two and
consists of odd integers. In the middle product, 4,u⁴,v⁴ are pairwise coprime.
Finally n,n−1,n−2 are pairwise coprime because n is odd and their only
nonconsecutive difference is two. This proves the seven-block assertion.

Let K=2x²+2x+1, the largest of the four blocks outside n−1. Direct expansion
gives

\[
2n-K^2=(x-3)(4x^3+4x^2+4x+8)+25>0.
\]

By (1), v>5u/8, hence

\[
8v^4>8(5/8)^4u^4=\frac{625}{512}u^4>u^4.
\]

It follows that u⁸<8u⁴v⁴<2n. Since v<u, the block v⁴ has the same square
bound, and the constant block four does too. All seven blocks therefore have
square less than 2n. Every entire prime power of their product lies in a
single block, by pairwise coprimality, proving assertion 1.

## Selected primes are paid

These statements also pay 2,3,5 when they were not included in S.

| Prime | Exact window valuation | Guaranteed carries in doubling n |
|---|---:|---|
| 2 | 2, because n−1=4x⁴ and x is odd | n≡5 mod 8 supplies at least two |
| 3 | 1, because n≡5 mod 9 and n−2≡3 mod 9 | the low base-three digits 12 supply two |
| 5 | 1, because x≡76 mod 125 gives n≡80 mod 125 | the low base-five digits 310 supply one |
| Selected ℓ≥7 | 0 | x≡1 mod ℓ gives window residues 5,4,3 |

For the five-adic calculation, 76⁴≡51 mod 125 and 4·51+1≡80 mod 125;
80 has exact five-adic valuation one. These are permanent low-digit carry
certificates, so unspecified higher digits cannot spoil them. This proves
assertion 2.

## The fresh prime is unpaid by at least D

Write e=4r and Q=4v⁴. The upper bound in (1) yields

\[
0<Q<4(7/10)^4u^4=\frac{2401}{2500}P^e<P^e.
\tag{3}
\]

Also Q≡4 modulo P^D. Its first D base-P digits are consequently 4 followed
by D−1 zeros. Since P≥11, doubling these digits produces no carry. Q has at
most e digits by (3), so its total carry count is at most e−D:

\[
V_P(Q)\le e-D.
\]

Now n=P^e Q+1. The checked boundary identity with offset one, and 2<P^e,
gives V_P(n)=V_P(Q). Since v is a P-unit, the exact valuation of n−1 is e;
n and n−2 are P-units. Thus

\[
v_P(W(n))-V_P(n)=e-V_P(Q)\ge D.
\]

This proves assertion 3. It also shows the exclusion passes near its natural
boundary: (1) gives Q>P^e/2, while (3) gives Q<P^e, and consequently

\[
\boxed{\frac12P^{8r}<n<P^{8r},\qquad
       \sqrt n<P^{4r}<\sqrt{2n}.}
\tag{4}
\]

For n<P^{8r}, use the integer inequality Q≤P^e−1 and P^e>1. The offending
prime power has enough magnitude for the necessary test; its digit pattern
still leaves D carries missing.

## Explicit cutoff-versus-height version

For any integer Y≥7, let S be exactly the set of primes at most Y, let P be the least
prime above Y, and let \(\mathcal P(Y)=\prod_{\ell\le Y,\ \ell\text{ prime}}\ell\).
Then M=75\(\mathcal P(Y)\). With B=0, choose r minimally so that
P^r>40P^D M. Hence

\[
40P^D M<u\le40P^{D+1}M.
\]

Combining this with (4) produces a counterexample in the explicit height range

\[
\boxed{
\tfrac12\bigl(3000P^D\mathcal P(Y)\bigr)^8<n<
\bigl(3000P^{D+1}\mathcal P(Y)\bigr)^8.}
\tag{5}
\]

No theorem about prime distribution is needed for (5). The prime cutoff can
vary, every prime below it is paid, and the complete prime-power size sieve
still passes. Thus a finite-height proof cannot treat those two properties
together as sufficient. This does not exclude a selection rule that uses the
remaining quotient digits, a more restrictive factorization pattern, or other
global information.

## Relationship to current work and known literature

The only checked research identity reused is w10's
`Research.Erdos396.BoundaryCarry.centralBinom_block_valuation`, source SHA256
`19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`, at
[same-repository c5d8bcb](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/BoundaryCarry.lean).
Its source is unchanged in the subsequently observed w10 state aa7550c.

Pomerance's [2015 paper](https://math.dartmouth.edu/~carlp/amm2015.pdf), Theorem 3
and its proof on pp. 639–642, already give the square-root large-prime
obstruction, the upper-density bound 1−log 2, and successful single shifted
factors from two primes with ratio between 3/2 and 2. Section 7, Theorem 4 on
p. 642, relates shifted single-factor divisibility to the governor set up to
a density-zero difference. Those results are not being counted again here.
The seven-block counterfamily and its finite-S, arbitrary-deficit, finite-height
quantifiers are the concrete new derivation in this workspace. Literature
priority has not been exhaustively assessed.

`smooth_counterfamily.py` constructs exact examples and checks the congruences,
factor identities, pairwise gcds, block bounds, selected-prime payments, and
fresh-prime deficit using Legendre sums. It never factors the large window
blocks: their coprimality and size are a certificate for every prime-power
bound. The separate audit checks small cases directly against integer binomial
coefficients. These computations supplement the proof; they do not replace a
Lean kernel check or establish a successful Erdős 396 endpoint.
