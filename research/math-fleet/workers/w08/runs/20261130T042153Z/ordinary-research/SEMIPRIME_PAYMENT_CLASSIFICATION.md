# Exact semiprime payment classification and wider sufficient intervals

This extends the sufficient criterion in `BALANCED_SEMIPRIME_CRITERION.md`
without modifying that frozen note. It proves an exact local
classification under a stated size hypothesis, and a wider sufficient
criterion that does not need that hypothesis. Neither statement supplies
the missing simultaneous semiprime endpoints.

As before, put `C(n)=binomial(2n,n)` and `V_p(n)=v_p(C(n))`.

## 1. A wider sufficient criterion for every coefficient

Let `c≥1`, let `p<q` be distinct primes with `p>c`, and set

\[
n=c p q+c-1.
\]

For any integer `a` with

\[
c^2\le a\le2c^2-1,
\]

the ratio condition

\[
\frac{2a+1}{2c}<\frac qp<\frac{a+1}{c}
\tag{1}
\]

implies `V_p(n)≥1` and `V_q(n)≥1`.

**Proof.** The interval gives

\[
a p+\frac p2<cq<(a+1)p,
\]

so the units digit of `cq` in base `p` exceeds `p/2` and produces a carry.
It also gives `cp<q<2cp`: the lower bound follows from `a≥c²`, and the
upper bound from `a+1≤2c²`. Therefore `q/2<cp<q`, so the base-`q` units
digit of `cp` produces a carry. Apply the checked boundary identity to
`n=p(cq)+(c−1)` and `n=q(cp)+(c−1)`. The low offset is smaller than both
primes and every added boundary term is nonnegative. Both carries survive
at `n`.

There are exactly `c²` pairwise disjoint intervals (1), each of length
`1/(2c)`. Their total length in the ratio variable is `c/2`. This is an
ordinary length of a set of real ratios, not a probability or a count of
prime pairs. For `c=19`, this supplies 361 intervals with total length
`19/2`, all contained in `(19,38)`.

For a window of width `L`, require `p_c>L` for every index `1≤c≤L`,
`N+1−c=c p_cq_c`, and any one interval (1) for the corresponding pair.
If every prime at most `L` is paid, then the same pairwise distinctness and
valuation-one argument as in the original note proves

\[
\prod_{j<L}(N-j)\mid C(N).
\tag{2}
\]

The full exact R4 admissibility hypotheses can discharge that small-prime
premise. Generic normalization depth alone is not substituted for it.

### Equivalent large-factor location in this sufficient family

Writing `m=n−(c−1)=c p q`, the inequalities `cp<q<2cp` give

\[
m<q^2<2m.
\tag{3}
\]

Thus the larger factor lies between `sqrt(m)` and `sqrt(2m)`; its own
payment is automatic. The remaining requirement in (1) is that
`cq mod p > p/2`, which pays the smaller factor. This separates an
explicit prime-size interval from an explicit residue condition, while
keeping both factors tied to the same window term.

## 2. An exact two-prime classification when the smaller prime is large

**Theorem.** Let `c≥1`, let `p<q` be primes, and assume

\[
p>4c^2.
\tag{4}
\]

Put `n=c p q+c−1` and `r=q/p`. Then both primes are paid if and only if

\[
1<r<2c,\qquad \{cr\}>\frac12,\qquad
\left\{\frac cr\right\}>\frac12.
\tag{5}
\]

Here braces denote fractional part. When `q<2cp`, the exact valuations
are

\[
\begin{aligned}
V_p(n)&=\mathbf1_{\{cr\}>1/2},\\
V_q(n)&=\mathbf1_{\{c/r\}>1/2}.
\end{aligned}
\tag{6}
\]

When `q≥2cp`, `V_q(n)=0`, so simultaneous payment is impossible.

### Proof and strict boundaries

Let `j=c−1`. Condition (4) gives `2j<p<q`. Thus the low-offset valuation
and the correction term in the boundary identity are both zero, leaving

\[
V_p(n)=V_p(cq),\qquad V_q(n)=V_q(cp).
\tag{7}
\]

If `q≥2cp`, equality is impossible: `2cp` is even and greater than two,
whereas `q` is prime. Hence `2cp<q`, and doubling `cp` creates no base-`q`
carry.

Now suppose `q<2cp`. Then

\[
2cq<4c^2p<p^2,\qquad
2cp<q^2.
\tag{8}
\]

For the second inequality, `p>4c²≥2c` gives `2cp<p²<q²`.
Hence no carry at the second or any higher power of either prime is
possible when doubling the relevant cofactor. The only possible carry
comes from its units digit, proving (6). An equivalent digit argument is
that `floor(cq/p)<2c²`, whose doubled digit plus a possible incoming carry
is less than `p`; the `q` case has top digit at most `c−1`.

There are no ambiguous half-integer boundaries. Both primes are odd under
(4), so a remainder equal to `p/2` or `q/2` is impossible. Similarly
`cq/p` and `cp/q` cannot be integers: the first would force `p|c` or
`p=q`, and the second would force `q|c` or `p=q`. Thus the open intervals
and strict inequalities in (5) match the exact integer carry tests.

The size hypothesis is a sufficient clean threshold, not an optimality
claim. It cannot simply be removed from this exact first-digit
classification. For example `c=2,p=5,q=11` gives `n=111`, with

\[
V_5(111)=V_{11}(111)=1,
\]

but `cq mod p=22 mod5=2<5/2`. Its base-5 payment occurs at a higher digit.
This is a local two-prime example; no full-window divisibility or R4
alignment is asserted for `n=111`.

## 3. The complete finite union of ratio intervals

For fixed `c`, define

\[
\mathcal R_c=
\bigcup_{\substack{c\le a\le2c^2-1\\0\le b\le c-1}}
\left(
\max\!\left(\frac{2a+1}{2c},\frac c{b+1}\right),
\min\!\left(\frac{a+1}{c},\frac{2c}{2b+1}\right)
\right),
\tag{9}
\]

where intervals with lower endpoint at least their upper endpoint are
discarded. Then (5) is exactly `r∈R_c`. In fact `a=floor(cr)` and
`b=floor(c/r)` are uniquely determined by the ratio, so the nonempty
intervals are disjoint.

The earlier near-equal interval

\[
\left(\frac{2c+1}{2c},\frac{2c}{2c-1}\right)
\]

is the case `a=c,b=c−1`. The wider sufficient family (1) consists exactly
of the `b=0` intervals. The finite union therefore includes both families
and all other possibilities under the clean threshold (4).

For example, `R_1=(3/2,2)`. For `c=2` the complete list is

\[
(5/4,4/3),\quad(9/4,5/2),\quad(11/4,3),\quad
(13/4,7/2),\quad(15/4,4).
\]

At `c=19`, exact rational interval arithmetic gives 497 nonempty disjoint
intervals; the 361 intervals with `b=0` are the explicitly proved
subfamily above. Interval lengths do not establish any statistical
independence across the different window indices.

## 4. What this changes in the remaining construction problem

For a fixed exact R4 modulus `M` and `N+1=Mu`, the remaining requirement
can now use the wider condition

\[
\frac Mc u-1=p_cq_c,\qquad
p_c>4L^2,\qquad \frac{q_c}{p_c}\in\mathcal R_c
\quad(1\le c\le L).
\tag{10}
\]

It is a completely explicit sufficient condition for the target. Within
the class in which all normalized factors are distinct-prime semiprimes
with smaller prime above `4L²`, it is also the exact large-prime payment
condition. The smaller threshold `p_c>4c²` can be used separately at each
index. The wider sufficient family in Section 1 only needs `p_c>L`.

This avoids unnecessarily restricting all pairs to the tiny near-equal
interval, but does not prove a common value of `u`. The values in (10)
share their parameter; a prime-pair count for one index does not provide
the required joint count. The quadratic-affine obstruction in the earlier
note also remains: a single quadratic endpoint cannot split all four
first normalized factors into fixed rational affine pairs.

## Sources and checks

The only carry input is the checked same-repository boundary identity,
SHA256 `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`,
at commit `c5d8bcb83f815fd6bb5e8e19ae830681c58f075d`, path
`research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/BoundaryCarry.lean`.
All interval and cofactor deductions are proved above.

The reproducible script `semiprime_payment_classification.py` uses an
exact prime sieve, Legendre floor sums at the sample endpoint, and
rational interval arithmetic. It checks the classification on 94,036
prime pairs for `c=1,…,19`, including pairs beyond the upper ratio
boundary. It separately checks 30,562 sufficient-corridor pairs, allowing
primes below `4c²`, and records the `n=111` threshold-scope example.
The output `semiprime_payment_classification_audit.json` has SHA256
`dc648279521e6b0850df018e4b378c12045c98a6ce1b8e2fce8d40b5b647f5f1`.

An independent root audit, `semiprime_corridor_root_audit.py`, also checks
the exact classification and both sufficient families through `c=25`.
Its separate report is `SEMIPRIME_CORRIDOR_ROOT_AUDIT.json`. These finite
checks corroborate the proof and boundary handling; they do not prove
the simultaneous existence condition or certify Lean compilation.
