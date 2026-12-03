# Convex order for every scalar suffix

For every integer `n≥4`, put `r=2n−2`. Fix a suffix (indeed any subset) of size `1≤h<n`. The total exponent on that subset in the left polynomial of MO121687 dominates in convex order the corresponding total exponent in the right polynomial. This proves all the original polynomial coefficients on every specialization with only two distinct levels.

## Scalar laws

Write `p=h/n`. Divide the exponent sums by `n` and center them. The left centered sum has law `Bin(r,p)−rp`. The right centered sum has law

    (1−p)·Σ_{i=1}^h ε_i + p·Σ_{i=1}^{n−h} η_i,

where all signs are independent and fair. This follows by summing the original centered exponent formula `σ_i−mean(σ)` over the designated subset, then using symmetry to flip the signs outside the subset. Complementary subsets negate the centered sums, so it is enough to treat `h≤n/2`. The case `h=1` is already proved in `../combinatorial/scalar-base-proof.md`.

## Independent blocks

For `h≥2`, divide the `n−h` outside signs into `h` groups with sizes `b≥1` differing by at most one. Add one inside sign to each. For each group define

    Z_b = (1−p) ε + p W,    W = η_1+...+η_b.

Writing `m=(n−h)/h=1/p−1`, every `b` is a floor or ceiling of `m`, so

    1/(b+2) ≤ p ≤ min(1/b,1/2).

At least two groups have `b≥m−1/2`. Indeed, if the fractional part of `m` is at most one half, every group qualifies. Otherwise more than half the groups have size `ceil(m)`, and `h≥2`. For these two groups we therefore also have `p≥2/(2b+3)`.

Use `d=2b+1` for those two groups and `d=2b+2` for the rest. Then `Σ d=2n−2`. It suffices to prove the two uniform block comparisons

    Bin(d,p)−dp  ≥cx  Z_b,

on the full range above for `d=2b+2`, and on the restricted range `p≥2/(2b+3)` for `d=2b+1`. Convex order is preserved by summing independent variables, by conditioning on all other summands one at a time.

## Large blocks, b≥256

We prove the comparison already for `d=2b+1` on the *full* range. Adding one independent centered Bernoulli(p) variable is a convex-order increase by Jensen's inequality, so the `d=2b+2` case follows.

Let `μ=dp`, `X~Bin(d,p)`, `Y=μ+Z_b`. Then

    2−3p ≤ μ ≤ 2+p,     p≤1/256,     bp≤1.

Both means equal `μ`. The support of `Y` lies in `[0,4]`: its endpoints are `(b+2)p−1` and `1+3bp`. The call of `X` is affine between consecutive integers and the call of `Y` is convex. It suffices to check the three thresholds `k=1,2,3`.

Write `P_0=(1−p)^d`. The elementary bound `(1+1/m)^m≤49/18` for positive real `m` follows from `log(1+1/m)≤1/m` and `e≤49/18`; the latter follows by summing the exponential series as in the scalar-base proof. Thus `(1−p)^{1/p−1}≥18/49`. Since `d≤2/p+1`,

    P_0 ≥ (18/49)^2 (1−p)^3 ≥ (18/49)^2 (255/256)^3 > 133/1000.

Also `E|pW|≤p sqrt(b)≤sqrt(p)≤1/16`.

* At `k=1` compare puts using equality of means. The left put equals `P_0`. The right put is `E(Z_b−(μ−1))_+` by sign symmetry. Because `Z_b≤1−p+|pW|`, this is at most `2p+1/16<133/1000`.
* At `k=2`, the left call is `μ−2+P_0(2+μ/(1−p))`, at least `−3p+(133/1000)(4−3p)`. Conditional on `W`, the mean of `|(1−p)ε+pW|` equals `max(1−p,|pW|)≤1`. Thus `E(Z_b)_+≤1/2` and the right call is at most `1/2+3p`. The lower bound exceeds this upper bound already at `p=1/256`, which is the worst endpoint.
* At `k=3`, the left call is
  `μ−3+P_0[3+2μ/(1−p)+μ(μ−p)/(2(1−p)^2)]`.
  Both `μ` and `μ−p` exceed `99/50`. The call is therefore at least
  `−1−3/256+(133/1000)[3+2(99/50)+(99/50)^2/2]`, greater than `1/16`.
  As `3−μ≥1−p`, the right call is at most `E|pW|≤1/16`.

## Small blocks, 1≤b≤255

The verification on the continuous parameter intervals uses exact rational arithmetic, not a grid approximation. The executable is `scalar_all.py`; the resulting certificate summary is `scalar-all-receipt.json`.

Let `L(p)=E(Bin(d,p)−k)_+` and `R(p)=E(dp+Z_b−k)_+` for fixed integers `b,d,k`. For the finite block ranges `0≤dp+Z_b≤5`, and both means equal `dp`, so it suffices to certify `k=1,2,3,4`. Each term in `R(p)` is a positive part of an affine function with positive slope, so `R` is increasing and convex. The binomial call is increasing and convex, with

    L'(p) = d Pr(Bin(d−1,p)≥k).

The derivative identity follows by differentiating the binomial Bernstein sum (the forward difference of the call sequence is the tail indicator). Monotonicity of the binomial tail gives convexity of `L`.

For each rational interval `[a,b']`, either `L(a)≥R(b')`, or the tangent line to `L` at one of its endpoints is at least `R` at both endpoints. In the second case that tangent is at least the secant line of `R`, and convexity places `R` below its secant and `L` above its tangent throughout the interval. The script verifies these sufficient comparisons by fractions and bisects an interval if necessary. All 510 block families are certified in 2,053 subintervals across their four thresholds, with maximum bisection depth two.

The exact sums used for checking the endpoints are

    L(p) = dp−k + Σ_{j<k} (k−j) binom(d,j) p^j (1−p)^(d−j)

for `k<d`, with zero for `k≥d`, and

    R(p) = 2^{−b−1} Σ_{σ=±1} Σ_{j=0}^b binom(b,j)
           ·max(0,σ−k+(d−σ+2j−b)p).

This completes both block comparisons and proves the scalar exponent convex order for every subset size.

## Consequences and scope

For inputs consisting of `n−h` copies of `z` and `h` copies of `z+u`, the coefficient of `z^{nr−k}u^k` is the difference of `E binom(T,k)` for the two exponent sums. These functions are convex on nonnegative integers when linearly interpolated, so every such coefficient is nonnegative. The same proof gives all single-threshold call inequalities in the suffix stop-loss formulation.

When two or more different non-minimum increments appear, the exact coefficient is a product of shifted binomial factors on dependent suffix sums. The independent block argument above proves the scalar marginals and provides no joint inequality by itself. The full multivariate theorem remains unresolved.

## Independent verification and prior overlap

Root independently re-ran the 510 finite families, verified 288 endpoint cases with independently written direct sums, and checked the analytic estimates and balanced partition. Its record is `../root/scalar-all-independent-review.json`. This argument has not been formalized in Lean. Earlier pre-existing work in PR #1009944 includes overlapping two-level coefficient faces; the convex-order statement for every subset size is the result of the block argument here.
