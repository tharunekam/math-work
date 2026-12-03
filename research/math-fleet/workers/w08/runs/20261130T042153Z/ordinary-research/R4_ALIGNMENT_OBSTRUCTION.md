# Exact R4 alignment excludes every translation of the square-centered counterfamily

Ordinary mathematical deductions from the exact selected-repository R4
alignment. No Lean compilation, catalog closure, or novelty claim is made.

## 1. Exact hypotheses and source

At repository snapshot `3b6b263ff8e2e361638a5e5ba920cb7989d174dc`, the source is
[`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean`](https://github.com/tharunekam/open-math-agents/blob/3b6b263ff8e2e361638a5e5ba920cb7989d174dc/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean),
Git blob `dc5d6dd8b3463f8d5600dea352d6ee35bd440c63`.
For `L=k+2≥19`, an R4 witness supplies an integer `s` with

\[
\lfloor\log_2(L+1)\rfloor\le s,\quad
s-1\le v_2(L!),\quad
L<2^{v_2(L!)-(s-1)},\quad 2^s-1\mid L!,
\]

and an endpoint `N≥L` satisfying

\[
M_{L,s}\mid N+1,\qquad
M_{L,s}=\frac{L!}{2^{s-1}}
       \prod_{L/2<p\le L}p.
\tag{1}
\]

The exact target additionally requires all prime payments above `L`; the
checked small-prime theorem then gives full-window divisibility. The first
obstruction below uses only alignment (1), not those remaining payments.

Write

\[
P_L=\prod_{p\le L}p,\qquad
Q_L=P_L\operatorname{lcm}(1,2,\ldots,L)
   =\prod_{p\le L}p^{\lfloor\log_p L\rfloor+1}.
\]

**Alignment depth.** Every admissible R4 modulus satisfies `Q_L | M_{L,s}`.
For `p=2`, this is the explicit binary-depth condition. For odd `p`, division
by `2^(s−1)` leaves its valuation unchanged. Put `b=floor(log_p L)`.
If `2p>L`, the factorial and the extra prime product each contribute one
copy, and `p²>L`. If `2p≤L` and `b=1`, the distinct factors `p,2p` in `L!`
contribute two copies. If `b≥2`, its distinct factors `p,p^b` contribute
`b+1` copies. In every case `v_p(M)≥b+1`.
This is also the ordinary content of R4's `small_pow_odd` helper together
with its binary alignment hypothesis.

All results in Sections 2–3 hold under the simpler hypothesis `Q_L | N+1`
for any `L≥3`. Section 4 assumes `L≥5`, hence applies to the exact R4 range.

## 2. Exact normalized factorization of an aligned window

For each `c∈{1,…,L}`, put

\[
r_c=\frac{N+1}{c}-1.
\]

Since `cP_L | Q_L | N+1`, this is a positive integer, and

\[
N+1-c=c\,r_c,\qquad
r_c\equiv-1\pmod{P_L}.
\tag{2}
\]

In particular every prime factor of `r_c` exceeds `L`, and

\[
v_p(N+1-c)=v_p(c)\quad(p\le L).
\tag{3}
\]

The factors `r_1,…,r_L` are pairwise coprime. Indeed, a prime dividing two
would exceed `L` and divide the nonzero difference of their window terms,
whose absolute value is at most `L−1`. This is impossible.
Multiplication gives the explicit decomposition

\[
\prod_{j=0}^{L-1}(N-j)=L!\prod_{c=1}^L r_c.
\tag{4}
\]

Thus alignment determines more than the small-prime valuation totals: each
remaining factor is individually `L`-rough and congruent to `−1` modulo the
whole small-prime product.

## 3. A large prime with odd exponent is forced in every term

Because `3≤L`, equation (2) gives `r_c≡2 mod3`. Therefore at least one prime
factor `p` of `r_c` satisfies

\[
p>L,\qquad p\equiv2\pmod3,\qquad v_p(r_c)\text{ is odd}.
\tag{5}
\]

To see this, factor `r_c`. No factor is 3. Primes congruent to 1 modulo 3
contribute 1 to the product, and a prime congruent to 2 contributes `−1` to
the power of its exponent. A product equal to `−1` requires an odd total
exponent among the latter primes, so at least one such exponent is odd.
Since `p>L≥c`, its exponent in `N+1-c` is the same.

**Consequences that require alignment alone.**

- No window term has all its prime factors above `L` to even exponents.
- In particular, no window term is a perfect square.
- More generally, no window term is `d z²` if every prime factor of `d`
  is at most `L`.
- There are at least `L` distinct primes above `L`, congruent to 2 modulo 3,
  with odd exponents somewhere in the window; distinct terms cannot share
  these primes.

Equivalently, if all large-prime exponents of a term were even, its factor
`r_c` would be a square, contrary to `r_c≡2 mod3`. This argument includes
`c=1`; no division by a zero quantity or assumption that `c` is a unit is used.

### Application to the reviewed counterfamily

Our counterfamily contains the central term `4x^4=(2x²)²`. For every
`L≥19`, every integer `x`, and every `0≤j<L`, an endpoint

\[
N=4x^4+j\ge L
\]

cannot satisfy any admissible exact R4 alignment. The conclusion applies to
**every translation** that keeps this central term inside the window. It is
stronger than the earlier endpoint-specific mod-5 observation for
`N=4x^4+1`, and it does not depend on the chosen fresh prime or the CRT lift.
Even multiplying the central square by an `L`-smooth fixed coefficient does
not remove the obstruction.

To adapt the construction, the central term itself must acquire a large
prime to an odd exponent. Preserving its original `4(uv)^4` form makes that
impossible. Introducing a different coefficient with large odd-exponent
prime factors would change the neighboring factorizations, so the old
whole-window size certificate would need a new proof. No such adaptation is
claimed here.

## 4. Full divisibility forces at least two distinct large primes per factor

Assume now `L≥5`, `N≥L`, `Q_L | N+1`, and full-window divisibility

\[
\prod_{j<L}(N-j)\mid C(N).
\tag{6}
\]

The powers of 2, 3, and 5 occurring in `Q_L` each exceed `L` and are pairwise
coprime. Their product divides `N+1`; hence

\[
N+1>L^3.
\tag{7}
\]

For each `c≤L`, equation (7) gives `r_c+1=(N+1)/c>L²`, so `r_c≥L²>1`.
We show that `r_c` cannot be a prime power `p^e`.

Here `p>L`, and (5), or just `r_c≡2 mod3`, implies that `e` is odd. If
`e=1`, then `p+1>L²`, so `p≥L²>2L`. Writing

\[
N=c p+(c-1)
\]

shows two base-`p` digits, both below `p/2`; there are no carries. But `p`
divides the window term `N+1-c`, contradicting (6).

If `e≥3`, write instead

\[
N=p^e c+(c-1),\qquad c-1<c\le L<p.
\]

The checked boundary-carry identity has no correction term here, since
`2(c−1)<p^e`. It gives

\[
V_p(N)=V_p(c-1)+V_p(c)\le2<e.
\tag{8}
\]

Each summand is at most one because its argument is less than `p`, so
doubling it can create only one carry. On the other hand `p^e` divides
`N+1-c` and hence the window; (6) requires `e≤V_p(N)`. This contradicts (8).

Every `r_c` therefore has at least two distinct prime divisors, all above
`L`. Since the `r_c` are pairwise coprime,

\[
\#\{p>L:\ p\mid\prod_{j<L}(N-j)\}\ge2L.
\tag{9}
\]

At width nineteen this requires at least 38 distinct primes greater than
nineteen. This is a necessary structural consequence, not a contradiction:
the endpoint and its prime factors are not bounded above by this statement.

### Relation to the stronger imposed prime-power size filter

If one separately imposes the all-prime filter

\[
p^{2v_p(\prod_{j<L}(N-j))}\le2N\quad\text{for every prime }p,
\tag{10}
\]

then the prime-power exclusion and (9) follow more directly. If `r_c=p^e`,
prime uniqueness in the window gives `v_p(window)=e`. Also `r_c≥L²>2c+1`,
and `N=c(r_c+1)−1`, so `r_c²>2N`, contradicting (10).
Accordingly, (9) is not an additional independent rejection criterion for a
search that already enforces (10) and exact alignment.

**Do not infer (10) uniformly from actual divisibility.** The checked
`Research.Erdos396.no_dvd_of_prime_power_offset` assumes
`p>2(L−1)`. For `L<p≤2(L−1)`, an initial low-block carry can change the
size threshold. The direct argument (8) is what covers those primes here;
using the uniform square bound without this distinction would be invalid.

## Sources and verification limits

- Exact R4 source and blob are pinned in Section 1.
- Checked boundary identity: same-repository commit
  `c5d8bcb83f815fd6bb5e8e19ae830681c58f075d`, file
  `research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/BoundaryCarry.lean`,
  SHA256 `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`.
- Prime-power obstruction helper:
  `research/hourly-lean/erdos396/PrimePowerExclusion.lean`, Git blob
  `31845ce9df14ea89b6b1d3c8f93ad4651456651a`; its strict prime-size hypothesis
  is retained above.
- The original counterfamily and its immutable independent review remain in
  `SMOOTH_COUNTERFAMILY.md` and `SMOOTH_COUNTERFAMILY_REVIEW.json`.

This note resolves the proposed translation/adaptation of that specific
square-centered family to exact R4 alignment: it is impossible. It does not
rule out other constructions or disprove R4's existential condition.
