# An explicit unbounded family preserving the aligned local exception

This is a separate addendum to the frozen
`R4_LOCAL_THRESHOLD_SHARPNESS.md`, SHA256
`bb91ea5dbfe634cd52cf3535f8d9741eaf3458e7d72c267da47ec569b734fc78`.
It does not change that note or its independent review target. The family
below preserves the concrete seed exactly and avoids any new digit search.

Write `C(n)=binomial(2n,n)` and `V_p(n)=v_p(C(n))`. Fix

\[
\begin{aligned}
L&=19, &s&=12, &p&=23, &j&=12,\\
M&=2743489034562276000,\\
q_0&=1800318514976012164504501,\\
N_0&=23^{19}q_0+12
 =134331613814595916924579668740094717436029261599999.
\end{aligned}
\]

The seed report establishes `M | N_0+1`, `23∤q_0`, `q_0<23^18`, and
`V_23(q_0)=18`. Its eighteen base-23 digits, most significant first, are

    [12,17,12,22,17,19,13,13,19,18,13,17,16,18,21,14,18,16].

The factorization

\[
M=2^5 3^8 5^3 7^2 11^2 13^2 17^2 19^2
\]

shows that `gcd(23,M)=1`. One explicit period is

\[
T=\varphi(M)=469202530148352000,
\qquad 23^T\equiv1\pmod M.
\tag{1}
\]

Euler's theorem proves (1); modular binary exponentiation also verifies
the displayed numerical congruence without constructing `23^T`.
Any smaller positive period could be used instead. No assertion that this
period is minimal is made.

## Exact family and all-threshold statement

For each integer `m≥0`, set

\[
t=Tm,\qquad e_m=19+t,\qquad
q_m=23^t(q_0+1)-1,\qquad
N_m=23^{e_m}q_m+12.
\tag{2}
\]

Then

\[
\begin{gathered}
M\mid N_m+1,\qquad N_m\ge19,\\
v_{23}\!\left(\prod_{j=0}^{18}(N_m-j)\right)
 =V_{23}(N_m)=e_m,\\
2N_m<23^{2e_m}.
\tag{3}
\end{gathered}
\]

Moreover `N_m` and `e_m` both tend to infinity. Therefore for every integer
threshold `B`, there is an exactly R4-aligned endpoint `N_m>B` with all
primes at most nineteen paid, with the selected prime 23 exactly paid, and
with its squared prime-power size bound violated. Other large-prime
payments and full-window divisibility are not asserted.

### Alignment

By (1), `23^t≡1 mod M`. Consequently `q_m≡q_0 mod M` and
`23^(19+t)≡23^19 mod M`, giving

\[
N_m+1\equiv23^{19}q_0+13=N_0+1\equiv0\pmod M.
\]

The fixed pair `(L,s)=(19,12)` satisfies every exact deep-R4 admissibility
hypothesis: `v_2(19!)=16`, `12≥floor(log_2 20)=4`, `11≤16`,
`19<2^(16−11)=32`, and `2^12−1=4095 | 19!`. Thus the existing R4
small-prime payment theorem applies to every endpoint in this family.
This use relies on the full admissibility hypotheses, including the
Mersenne divisibility, rather than on alignment depth alone.

### Exact carry count, including the initial member

The identity

\[
q_m=23^tq_0+(23^t-1)
\]

means that `q_m` has the eighteen digits of `q_0` followed by exactly `t`
digits equal to 22. When `t=0`, the appended block is empty and `q_m=q_0`.
All `18+t=e_m−1` digits are at least twelve, so each creates an outgoing
carry when the number is doubled. The final outgoing carry is absorbed by
the next zero digit, without an additional carry. Therefore

\[
V_{23}(q_m)=18+t=e_m-1.
\]

For `t=0`, the units digit is 16; for `t>0`, it is 22. In both cases
`23∤q_m`. In `N_m`, the units digit 12 creates one carry, the next zero
absorbs it, and a zero block separates that carry from the high `q_m`
digits because `e_m≥19`. Hence `V_23(N_m)=1+V_23(q_m)=e_m`.

Equivalently, the checked boundary identity has no correction at this
split, since `24<23^e_m`, and gives the same equality. A formal proof can
also count the appended block with that identity: `V_23(23^t−1)=t`,
while `(2q_0+1) mod23=10` makes its boundary correction zero. This describes
a proof route, not a claim that the extension has compiled.

Since `N_m−12=23^e_m q_m` and `q_m` is a 23-unit, that term has valuation
exactly `e_m`. A prime larger than the window width cannot divide two
window terms. Thus the whole window has the same valuation.

### Strict size inequality and unboundedness

From `q_0≤23^18−1`,

\[
q_m\le23^{18+t}-1=23^{e_m-1}-1.
\]

It follows that

\[
N_m\le23^{e_m}(23^{e_m-1}-1)+12
 <23^{2e_m-1},
\]

and multiplication by two gives `2N_m<23^(2e_m)` since `2<23`.
Also `q_m≥1`, so `N_m≥23^(19+Tm)+12`. With `T>0`, this tends to infinity
and supplies the all-threshold quantifier.

## Provenance and verification boundary

The seed and its exact arithmetic are in
`aligned_local_threshold_example.json`, SHA256
`c95c8fa695d0d02bc47a7400c8d9409d6d31db3809d385e1c62107e15408a8e9`.
The explicit lifting formula was proposed in the independent formal-review
subchat and checked here from the displayed digits and modular identities.

The exact R4 source is
[`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean`](https://github.com/tharunekam/open-math-agents/blob/3b6b263ff8e2e361638a5e5ba920cb7989d174dc/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean),
Git blob `dc5d6dd8b3463f8d5600dea352d6ee35bd440c63`.
The checked boundary source has SHA256
`19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`.
This addendum is an ordinary proof; any Lean implementation has a separate
source, guard, and actual checker status.
