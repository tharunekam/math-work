# Independent audit: JSP-000550 / Erdős 677

Status: **A validated research search and an exact finite-witness checker.
No full solution, no counterexample, and no acceptance claim.**

The target is the original statement at
https://www.erdosproblems.com/677 : for natural `n,m` and positive `k`,
if `m >= n+k`, then the LCMs of `n+1,...,n+k` and `m+1,...,m+k` differ.
The finite witness validator insists on equal positive lengths, natural
starts, the stated disjointness condition, and exact LCM equality.

## Files and receipt

`validate677.py` independently implements Euclid's algorithm and interval
LCMs using arbitrary-precision integers. Its witness-validation path does
not import the search program, use floating point, or rely on factoring.
For any claimed counterexample it can emit every gcd/LCM accumulation step.
This is a computational checker, not a Lean kernel proof.

The audited search source is `../b/structured_lcm_search.py`, SHA-256
`21c52164b7c5dfec7df414794a2937b4d482e84a37691143bdd7d9923f51c2a2`.
The source was hashed before and after the independent audit; it was stable.

`validate677-receipt.json` records all controls, the validator hash, search
hash, and the bounded checks. All assertions passed:

- 2,412 direct interval-defect checks, lengths 1 through 12;
- coefficient generation compared with independently reduced divisor pairs;
- exact rational root bounds checked with integer inequalities;
- 4,176 rational directions for lengths 2 through 10 compared with 250,560
  direct integral-scale evaluations;
- 644 length-five directions compared with direct polynomial evaluations;
- positive polynomial controls recovered and rejected for overlap;
- four known unequal-length LCM equalities rejected for unequal lengths.

The finite enumerations are implementation sanity checks. Their successful
outcome is not a proof of the conjecture or an exhaustive height bound.

Reproduce from the workspace root:

```sh
python3 lane-20261204/a/validate677.py audit \
  --search-source lane-20261204/b/structured_lcm_search.py \
  --reports lane-20261204/b/k5-cf-d60-c12.json \
    lane-20261204/b/k6-cf-d60-c8.json \
    lane-20261204/b/k7-cf-d120-c24.json \
    lane-20261204/b/k8-cf-d120-c24.json \
  --out lane-20261204/a/validate677-receipt.json
```

Validate a later claimed counterexample directly with
`validate677.py check --n N --m M --k K --trace`, or validate every entry in a
search report's `counterexamples` array using `validate677.py report FILE`.
An empty array is recorded as empty; it is not treated as negative proof.

## 1. Necessary coefficient pairs

Write

\[
P(n,k)=\prod_{i=1}^k(n+i),\qquad
D(n,k)=P(n,k)/M(n,k),\qquad L=\operatorname{lcm}(1,\ldots,k).
\]

The defect bounds are

\[
c:=k!/L\mid D(n,k)\mid(k-1)!.
\]

For completeness, fix a prime `p`. Let `c_e` count multiples of `p^e` in
the interval, and let `E` be the largest valuation of any interval term.
Then

\[
v_p(D)=\sum_{e\ge1}\max(c_e-1,0).
\]

An interval of `k` consecutive integers contains either the floor or the
ceiling of `k/p^e` multiples. Consequently

\[
\sum_{p^e\le k}(\lfloor k/p^e\rfloor-1)
\le v_p(D)
\le\sum_{e\ge1}\lfloor(k-1)/p^e\rfloor.
\]

These are exactly the valuations of `k!/L` and `(k-1)!`.

Put `Q=L/k`, so `(k-1)!=cQ`. If equal-length intervals have equal LCMs,
then `D(n,k)=cu`, `D(m,k)=cv` for divisors `u,v` of `Q`. Since `m>n`,
their products strictly increase, hence `v>u`. Write `u=ga`, `v=gb` with
`gcd(a,b)=1`. The necessary product identity is

\[
aP(m,k)=bP(n,k),\qquad a<b,\qquad ab\mid Q.
\]

Moreover the common normalized factor satisfies exactly

\[
g\mid\gcd(Q/a,Q/b)=Q/(ab).
\]

Conversely, those conditions on `a,b,g` reconstruct all pairs of divisors
`u<v` of `Q`. They do not ensure that a particular interval realizes those
defects. This is why an exact final LCM check remains necessary.

For `k=5`, `L=60`, `c=2`, and `Q=12`. The seven reduced pairs and possible
normalized common factors are:

| a | b | Possible g | Possible (D(n,5), D(m,5)) |
|---|---|---|---|
| 1 | 2 | 1,2,3,6 | (2,4), (4,8), (6,12), (12,24) |
| 1 | 3 | 1,2,4 | (2,6), (4,12), (8,24) |
| 1 | 4 | 1,3 | (2,8), (6,24) |
| 1 | 6 | 1,2 | (2,12), (4,24) |
| 1 | 12 | 1 | (2,24) |
| 2 | 3 | 1,2 | (4,6), (8,12) |
| 3 | 4 | 1 | (6,8) |

`ratios(5)` generates precisely these pairs. The direct defect pattern can
exclude some displayed hypothetical pairs; including them cannot lose a
counterexample.

## 2. Exact algebraic-root enclosure

For a positive integer scale `S=10^digits`, the code computes the integer
kth root of `floor(b*S^k/a)`. For any positive real `X`,

\[
\left\lfloor\sqrt[k]{\lfloor X\rfloor}\right\rfloor
=\lfloor\sqrt[k]{X}\rfloor.
\]

Indeed an integer `r` obeys `r^k <= floor(X)` exactly when `r^k <= X`.
The code additionally asserts the two defining integer inequalities

\[
ar^k\le bS^k<a(r+1)^k.
\]

Thus `(b/a)^(1/k)` belongs to `[r/S,(r+1)/S)`. This step loses no root
through floating-point error or premature floor division. The continued
fraction selection and its bounded direction coverage are audited
separately in lane C.

## 3. Length-five integral scales

Put `x=n+3`, `y=m+3`, `x=dq`, `y=dp`. The product polynomial is

\[
F(t)=t(t^2-1)(t^2-4).
\]

After division by the positive factor `d`, the necessary equation is

\[
A z^2+Bz+C=0,\quad z=d^2,
\]

where

\[
A=ap^5-bq^5,\quad B=-5(ap^3-bq^3),\quad C=4(ap-bq).
\]

`length_five_scales` tests the exact integer discriminant, both signs in the
quadratic formula, exact divisibility by `2A`, positivity, and the perfect
square condition on `z`. `isqrt` is exact. A negative denominator causes no
problem: remainder zero is equivalent to divisibility for either sign.

In the intended domain (`a,b` one of the seven pairs, coprime `p>q>0`),
`A` cannot vanish: `b/a` is not a rational fifth power. More generally,
simultaneous `A=B=0` is impossible for positive `a,b,p,q` with `p>q`, since
division of the two equalities would give `p^2=q^2`. The helper's empty
return in that degenerate branch therefore loses no admissible candidate.

All positive integral scales are returned for each direction. Recovering
`n=dq-3`, `m=dp-3`, then rejecting `n<0` or `m<n+5`, precisely implements
the original positive-term and disjointness conditions.

## 4. General integral scales: monotone signs, not a monotone polynomial

For `k>=2`, use `x=2n+k+1`, `y=2m+k+1`, and

\[
F_k(t)=\prod_{j=1}^k(t+2j-k-1).
\]

Fix `p>q>0`, and restrict to `dq>k-1`. Pair the roots `r,-r` of this
polynomial. If `k` is odd there is also a zero root, which contributes a
constant `p/q` to the ratio. Therefore

\[
R(d):=\frac{F_k(dp)}{F_k(dq)}
=\left(\frac pq\right)^k
 \prod_{r>0}
 \frac{1-r^2/(d^2p^2)}{1-r^2/(d^2q^2)}.
\]

For `t=d^2`, each nonconstant factor has the form

\[
\frac{t-r^2/p^2}{t-r^2/q^2}
=1+\frac{r^2/q^2-r^2/p^2}{t-r^2/q^2}.
\]

Its numerator correction is positive and its denominator increases. Every
factor is positive, greater than one, and strictly decreasing. There is
at least one paired nonzero root for `k>=2`. Hence `R` strictly decreases
to `(p/q)^k` throughout the relevant range.

This proves the following implementation decisions:

1. If `a*p^k >= b*q^k`, then `R(d)>(p/q)^k>=b/a` for every allowed `d`.
   The early rejection, including its equality case, is valid.
2. The integer lower bound is
   `max(ceil((k+1)/q), ceil(2k/(p-q)), 1)`. These are exactly the
   inequalities `n>=0`, `m-n>=k`, and `d>=1`, before imposing parity.
3. The sign of `f(d)=aF_k(dp)-bF_k(dq)` is the sign of `R(d)-b/a`, since
   `F_k(dq)>0`. **The proof requires monotonicity of the sign, not of
   the numerical polynomial `f`.** The sign can change at most once.
4. If `f(low)<0`, every larger scale is also strictly negative. If it is
   zero, that scale is the only possible root in the allowed range.
5. Otherwise the strict limit `(p/q)^k<b/a` guarantees that repeated
   doubling eventually reaches a nonpositive sign. Integer binary search
   then locates the first nonpositive integer scale. It returns a scale
   exactly when the value there is zero.
6. The final parity tests on `dq-k-1` and `dp-k-1` are necessary and
   sufficient for integral starts. Testing intervening scales of the
   wrong parity cannot hide another root, because at most one root exists.

Thus `general_scales` covers **all** integral positive/disjoint scales in
each supplied rational direction, with no scale cutoff. This conclusion
does not imply that the direction generator covers every direction.
For `k=1` there are no normalized coefficient pairs, and the main search
never calls this strict-monotonicity helper in that exceptional case.

## 5. Rejection controls

These equalities are true but are not counterexamples:

| Left interval | Right interval | Common LCM | Reason rejected |
|---|---|---|---|
| 5,6,7 | 14,15 | 210 | Unequal lengths |
| 4,5,6,7 | 20,21 | 420 | Unequal lengths |
| 9,10,11,12 | 44,45 | 1980 | Unequal lengths |
| 154,155,156 | 1364,1365 | 1861860 | Unequal lengths |
| 3,4,5 | 4,5,6 | 60 | Overlap |
| 1,2,3,4,5 | 2,3,4,5,6 | 60 | Overlap |
| 5,6,7,8,9 | 6,7,8,9,10 | 2520 | Overlap |

The last two are also positive controls for the length-five quadratic
solver: `(a,b,p,q,d)=(1,6,4,3,1)` and `(1,2,8,7,1)` respectively.

## 6. Remaining mathematical gap

No generated direction has produced a valid counterexample. The search
does not establish that every possible direction was generated. Even an
exhaustive proof for `k=5` would leave the unrestricted original problem
open for other lengths. None of these artifacts should be submitted as a
complete solution or presented as a new proof of the conjecture.

