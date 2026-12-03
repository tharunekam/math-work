# Exact R4 alignment does not remove the initial-carry exception

This note disproves the local implication: exact R4 alignment and payment at
a prime `p>L` imply `p^(2e)≤2N`, where `e` is that prime's full window cost.
The implication can fail for `L<p≤2(L−1)`.

The example pays every prime at most `L` and also pays the selected prime.
**Full-window divisibility and the other large-prime payments are not
asserted.** This is not a counterexample to any separately proved global
necessary condition. It identifies a missing hypothesis in the proposed
local argument.

## 1. An exact width-nineteen example

Use the exact deep R4 choice

\[
L=19,\qquad s=12,\qquad
M=\frac{19!}{2^{11}}(11\cdot13\cdot17\cdot19)
 =2743489034562276000.
\]

The R4 conditions hold: `v_2(19!)=16`, `19<2^(16−11)=32`, and
`2^12−1=4095` divides `19!`. Also `floor(log_2 20)=4≤12`.
Set

\[
\begin{aligned}
N&=134331613814595916924579668740094717436029261599999,\\
q&=1800318514976012164504501.
\end{aligned}
\]

The exact integer identities are

\[
\begin{aligned}
N+1&=M\cdot48963787397104921106123547246600,\\
N&=23^{19}q+12.
\end{aligned}
\tag{1}
\]

The eighteen base-23 digits of `q`, most significant first, are

    [12,17,12,22,17,19,13,13,19,18,13,17,16,18,21,14,18,16].

Every digit is at least twelve, so each produces an outgoing carry when `q`
is doubled. Thus `V_23(q)=18`. The units digit 12 of `N` produces one
additional carry, and the subsequent zero digit absorbs it. The zero block
ends before the digits of `q`, so `V_23(N)=19`.

The last digit of `q` is 16, hence `23∤q` and `v_23(N−12)=19`. Since
`23>19`, no other term in the width-nineteen window is divisible by 23.
Therefore

\[
v_{23}\!\left(\prod_{j=0}^{18}(N-j)\right)
=19=V_{23}(N).
\tag{2}
\]

Nevertheless,

\[
\begin{aligned}
2N&=268663227629191833849159337480189434872058523199998,\\
23^{38}&=5567468501746134532846058029734065138452687762629169>2N.
\end{aligned}
\tag{3}
\]

The exact local valuation table is:

| Prime | Full window cost | Central-binomial payment |
|---:|---:|---:|
| 2 | 16 | 95 |
| 3 | 8 | 56 |
| 5 | 3 | 41 |
| 7 | 2 | 27 |
| 11 | 1 | 22 |
| 13 | 1 | 17 |
| 17 | 1 | 19 |
| 19 | 1 | 20 |
| 23 | 19 | 19 |

The table uses Legendre floor sums and an independent carry count; no huge
binomial coefficient is expanded. The exact recipe and output are
`aligned_local_threshold_example.py` and `aligned_local_threshold_example.json`.
The bounded digit search found this example after 11,220 quotient candidates.
There is no minimality claim.

## 2. Arbitrarily large examples in every coprime progression

Compatibility with alignment is structural, not an isolated numerical
accident. Write `V_p(n)=v_p(binomial(2n,n))`.

**Theorem.** Let `p=2h+1≥5` be prime, let `h+1≤j<p`, and fix `M≥1` coprime
to `p` and any residue `a mod M`. For every threshold `B`, there are integers
`e≥2`, `q≥1`, and `n>B` such that

\[
n=p^e q+j,\qquad n\equiv a\pmod M,\qquad
v_p(n-j)=V_p(n)=e,\qquad p^{2e}>2n.
\tag{4}
\]

If also `j<L<p`, the prime has exactly this cost in the full width-`L`
window. No assertion about other window primes is part of the theorem.

**Construction.** Choose `T≥1` with `p^T≡1 mod M`; for `M=1`, take `T=1`.
Take a sufficiently large multiple `e` of `T`, and put `d=e−1`. Start with
the `d`-digit number

\[
q_0=(h+1)\sum_{i=0}^{d-1}p^i.
\]

Let `I` consist of the multiples of `T` among these digit positions.
Every `p^i` for `i∈I` is 1 modulo `M`. By increasing `e`, arrange

\[
(h-1)\,\#I\ge M-1.
\]

Choose `z∈[0,M−1]` congruent to `a−j−q_0` modulo `M`. Write
`z=∑_{i∈I}b_i`, with `0≤b_i≤h−1`, by filling successive summands up to
`h−1` until their sum reaches `z`. Set

\[
q=q_0+\sum_{i\in I}b_i p^i.
\]

All digits remain between `h+1` and `2h=p−1`; no adjustment overflows.
Also `q≡a−j mod M` and `p^e≡1 mod M`, giving `n≡a mod M`.

Doubling `q` produces exactly `d=e−1` carries, and its units digit is nonzero,
so `p∤q`. Since `h+1≤j<p`, `V_p(j)=1`. The checked boundary identity,
with `2j<p^e`, gives

\[
V_p(n)=V_p(q)+V_p(j)=e.
\]

Exact divisibility of `n−j` follows from `p∤q`. Furthermore,

\[
q\le p^{e-1}-1,\qquad
n\le p^e(p^{e-1}-1)+(p-1)<p^{2e-1},
\]

so `2n<p^(2e)` because `p>2`. Finally,
`q≥(h+1)p^(e−2)` implies `n≥(h+1)p^(2e−2)`, which tends to infinity.
This supplies the arbitrary-threshold quantifier in (4).

Taking `p=23,j=12,a=−1 mod M` for the exact width-nineteen modulus gives
arbitrarily large aligned examples paying 23 while violating its squared
size bound. The existing R4 small-prime theorem supplies all primes at most
nineteen at these endpoints.

## 3. Precise relation to the checked obstruction

The checked `no_dvd_of_prime_power_offset` requires `p>2(L−1)`; that
hypothesis makes the low-offset carry vanish. Here `p=23≤36` and `2j=24≥23`.
The extra carry is exactly what pays the nineteenth copy of 23.

The generalized threshold already recorded in the selected repository's
`research/math-fleet/workers/w06/THRESHOLD_AND_CARRY_NOTES.md` tracks this
correction as `delta=1`. This addendum supplies exact-alignment compatibility
and an explicit example of that case. It does not claim the threshold
observation itself is new.

The relevant exact source is the deep reduction
`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean`, Git blob
`dc5d6dd8b3463f8d5600dea352d6ee35bd440c63` in `tharunekam/open-math-agents`.
The universal boundary-carry identity is the previously checked w10 source
with SHA256 `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`.

This note is ordinary mathematics and exact integer arithmetic. Any separate
Lean candidate has its own source, guard, and actual checker status; it does
not inherit compilation from the older identity.
