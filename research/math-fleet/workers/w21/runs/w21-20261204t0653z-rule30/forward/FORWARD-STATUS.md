# Forward-orbit track: a precise open construction and a proved method limit

Target: `Rule30.centerColumn_not_eventually_periodic`.
All evolution ages here are nonnegative. No full proof, disproof or official
acceptance is claimed.

## Sources and attribution

The actual-row witness criterion and left-permutive transport are W09's
released `SPATIAL-WITNESSES-v1.md` at
08b0a4c08c609e90d7d2331140a507ea4e5a695f. Root is formalizing that criterion.
The later W09 recurrent-west note and independent review at
b213b5de3312bf87022b96491c1308e0f342fbe4 are saved under
`w21-rule30-prior/w09-resume/seed-growth/`. They establish linear recurrent
vocabulary lower bounds; they supply no unbounded anchored-witness family.

Sponsor PR533, by krzysztofwos, is open at immutable head
d710bc405f13f71947342bd827b9dd8111ed3a5d. Its exact
`Rule30HorizontalHearingSharpened.seven_cell_sharp_count` bounds the
**all-age** western vocabulary H(w), including transient ages, under a
hypothesized center period P from age T:
H(w) <= T + P floor(10 * 13^w / 11^w).
Its sampled-growth criterion and first-visit lower bounds belong to that
source, not to this work. I read the exact source but have not rebuilt its
82-file PR or its certificates. Cross-toolchain reuse requires checking the
actual dependencies, not treating a PR description as an axiom.

## 1. A sufficient actual-age coding hypothesis, still unproved

Write W_w(t) = (x(t,0),x(t,-1),...,x(t,-w)). For k>=1 inspect ages
0<=t<2^k at width w=4k. Let mu_k be the largest multiplicity of any word
among this finite sample. Finite counting gives

    H(4k) >= 2^k / mu_k.

Consequently, if mu_k is bounded by C k^a along an unbounded set of k
(for fixed positive C and nonnegative integer a), then

    H(4k) * 11^(4k) / 13^(4k)
       >= (29282 / 28561)^k / (C k^a),

which is unbounded. Indeed 2*11^4 = 29282 > 28561 = 13^4,
and an exponential of base greater than one dominates every fixed
polynomial. The sponsor sampled-growth criterion would then prove the
exact root. Injectivity of t -> W_(4k)(t) along unbounded k is a stronger
sufficient version with mu_k=1.

This is an explicit target for a uniform argument about the actual seed,
not a proved improvement or a full route. Finite samples cannot prove
bounded multiplicity along unbounded k. Generic left permutivity, support
growth, the Jen theorem, and W09's one-branch-per-width argument do not
supply that estimate. The unconditional moving-edge argument separates
only O(w) early ages. Right-edge odometer returns also do not supply it:
they compare bit positions relative to the moving right edge, whereas
W_w is anchored at the fixed spatial origin. A spatial translation cannot
silently be removed.

`probe_age_coding.py` tests this one hypothesis at k=1,...,14.
The output is finite experimental evidence only. Its integer-row encoding
agrees with the canonical Rule30 seed and update; the eight center bits
are checked against the canonical source's prefix theorem. No negative
age, arbitrary initial seed, or weakened center target is used.

The completed finite probe at 2026-12-04T07:21:33Z found exactly 2^k
distinct words for every tested k from 1 through 14. The largest sample
contains 16,384 ages at width 56. This is only the stated finite result;
the uniform multiplicity bound is unresolved. Exact results and the
script hash are preserved in `age-coding-probe.json`.

## 2. Exact age obstruction for the existing first-visit method

The source `Rule30HorizontalDiversity.Lower.first_visit` is preserved in
`first-visit-excerpt.lean.txt`, with its immutable reference in SOURCE.json.
Write rho for `radius lag = lag.getD 0`. The source theorem separately
uses `r` for an eastern spatial endpoint; it is not rho. The probe is
either the actual cell at age t, or the XOR of actual cells at ages t and
t+rho. A marked probe at position q therefore has q >= -(t+rho), since
both actual rows vanish strictly left of that bound.

Set f=q+h. Its hypotheses include

    support:    -(t+rho) <= q,
    visibility: -w+rho <= f,
    margin:     f+2(t+rho+f) <= min(eastern_bound-h,-rho).

The margin in particular gives 2t+3rho+3f<=0. Hence

    t+h <= 2t+rho+f <= -2rho-2f <= 2w-4rho.

The first inequality is support, the second is the margin, and the third
is visibility. Thus every such certificate satisfies

    t+h+4rho <= 2w.

This is a universal arithmetic consequence, requiring no additional sign
assumptions when expressed over integers. For the original natural ages
and lag it implies that the certified age is at most 2w. Reapplying the
same certificate with a different base age cannot evade the bound.

Therefore this existing fixed-width certificate cannot be iterated to
certify fresh words at exponentially large ages 2^(w/4). The conclusion
limits this particular sufficient certificate, not the actual Rule30
orbit or any other method. It neither proves an upper bound on H(w) nor
refutes the proposed age-coding hypothesis.

`FrontCertificateBound.lean` records the arithmetic statement with all
three hypotheses explicit. Its source is complete with no sorry/admit,
but Lean verification is pending. The independent `claims_audit` agent
checked both the inequality chain and its binding to the exact saved
source: `Front` marks q at base age t, `supported` gives the stated left
support inequality, and `first_visit` concludes uniqueness at age t+h
with exactly the stated visibility and margin. No spatial endpoint was
substituted for the lag radius.

## Remaining mathematical obligation

Produce an unbounded family of actual anchored spatial witnesses (root's
main route), or prove a new actual-seed growth statement such as the
bounded-multiplicity condition above. No such uniform statement has been
proved by this track. The finite-front certificate just analyzed cannot
supply exponential-age coverage at a fixed width by repetition alone.
