# A uniform dense-doubled-subset branch of H2

Let `n≥2`, `1≤s≤n`, and suppose `(s−1)/(n−1)≥16/17`. On a cumulative sorted chain of variables `a_i`, every coefficient of

    (Σ a_i/n)^(2s) − e_s(a_1²,...,a_n²)/binom(n,s)

is nonnegative. Consequently, every fixed H2 component with a doubled subset of such a size lies below its iid counterpart, because each independent singleton subset layer already lies below the corresponding power of the arithmetic mean.

For the last assertion, after symmetrizing positions, a uniformly chosen fixed-size singleton subset corresponds to uniform draws without replacement. For ordered nested slot requirements, successively assigning distinct labels from the most restrictive suffix to the least restrictive gives probabilities `(h−k)/(n−k)≤h/n` when k earlier labels were used and h are admissible. This proves the ordered coefficient inequality for the singleton layer.

## Top block calculation

At a top merger let g≥2 be the number of grouped labels, including the predecessor a and the g−1 equal largest labels a+z. The doubled subset has U labels among these g. Before including exterior factors, the z^d coefficient after averaging minus before averaging equals `a^(2U−d)D(U)`, where

    D(u) = binom(2u,d)[(1−1/g)^d−1+d/g−binom(d,2)/(g(2u−1))]

when 2u≥d≥2; set D(u)=0 otherwise. This follows by conditioning on whether the designated predecessor is among the u labels. Its count is 2 with probability u/g and 0 otherwise. Avoiding it in d draws has probability `1−(u/g)[1−(2u−d)_2/(2u)_2]`. For d=0,1 the difference is zero.

The bracket in D(u) increases with u. For `2u≥d`, the exterior multiplier

    E[a^(2u−d) Π_{i outside the top group and selected} a_i² | U=u]

is coefficientwise nondecreasing with u. Couple a uniform exterior subset of size s−u and one of size s−u−1 by removing a uniform element i. Its factor `a_i²` is replaced by `a²`, whose difference from `a_i²` is coefficientwise nonnegative on a sorted chain. Because the sign of D changes at most once, from negative to positive as u increases, it suffices to show `E D(U)≥0` for the ordinary hypergeometric law `U~Hyp(n,s,g)`.

## Scalar estimate

Let `p=1−1/g`, `f_d=p^d−1+d/g`. Weight the law of U by `binom(2U,d)`, treating a zero total weight as a trivial case. Under this tilt, the expectation of `1/(2U−1)` is at most its value under the d=2 tilt. Indeed, on U≥1 the ratio `binom(2U,d)/binom(2U,2)` is nondecreasing in U, including zero where necessary, while the tested reciprocal is decreasing. Under the d=2 tilt this expectation is exactly

    E U / E[U(2U−1)] = 1/[1+2(s−1)(g−1)/(n−1)],

by the first two hypergeometric factorial moments.

The quotient `g² f_d/binom(d,2)` is nonincreasing in d≥2. This is because it equals the expectation of `p^J`, where `J` is the lower of two distinct uniform indices from `{0,...,d−1}`. This identity follows either from summing the second differences of `p^d` or from the triangular weights `(d−j−1)/binom(d,2)`. The lower order statistic is stochastically nondecreasing with d. Since d≤2g in the nontrivial cases,

    g² f_d/binom(d,2) ≥ g[1+p^(2g)]/(2g−1).

The classical monotonicity of `(1−1/g)^g` for g≥2 gives `p^(2g)≥1/16`. It also follows by taking the logarithmic derivative `log(1−1/g)+1/(g−1)≥0` using `log(1+x)≤x`. Therefore

    [1+p^(2g)] · [1+2(s−1)(g−1)/(n−1)]
       ≥ (17/16)[1+(32/17)(g−1)] ≥ 2g−1.

Combining the inequalities gives precisely `E D(U)≥0`. Iterating the finite top-block mergers proves the stated ordered coefficient inequality. The constant 16/17 is sufficient; no optimality claim is made.

The sufficient density sharpens from 16/17 to 31/34 without changing the proof. See the three elementary g-ranges in `TOP_Q0.md`.
