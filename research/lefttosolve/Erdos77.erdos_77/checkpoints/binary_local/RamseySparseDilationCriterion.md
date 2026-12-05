# Sparse dilation data sufficient for the Ramsey root limit

Let R(n) denote the actual diagonal Ramsey number. For n≥1 let L(n)=log R(n) and a(n)=L(n)/n. The finite Ramsey bounds imply a is bounded, and L is nonnegative and nondecreasing. Under these structural facts, convergence on the dyadic subsequence and a one-sided comparison on countably many geometric rays suffice for the full limit.

## Criterion

More generally consider any nonnegative nondecreasing L on positive integers with bounded a(n)=L(n)/n. Write a_r(j)=a(3^r 2^j). Assume the following two conditions.

1. a_0(j) converges to a number c.
2. For every fixed nonnegative integer r, liminf as j→∞ of a_{r+1}(j)−a_r(j) is nonnegative.

Then a(n) converges to c. Conversely a convergent a satisfies both conditions. The first premise follows in particular if the sum of max(0,a_0(j)−a_0(j+1)) is finite. Indeed the total upward variation of its bounded partial sums is then finite as well. Condition 2 permits errors and rates depending arbitrarily on r.

For a fixed r induction gives liminf_j a_r(j)≥c. For an upper bound fix any t≥1 and s=ceil((r+t)log₂3). The t one-sided comparisons imply limsup_j(a_r(j)−a_{r+t}(j))≤0 by finite telescoping. Monotonicity gives

    a_{r+t}(j) ≤ (2^s/3^(r+t)) a_0(j+s).

The nonnegative rotation orbit of log₂3 is dense modulo one. Here log₂3 is irrational by unique factorization, and density is the elementary irrational rotation theorem (equivalently, arbitrarily small nonzero rotations obtained by the pigeonhole principle give arbitrarily fine nets). Choose arbitrarily large t with (r+t)log₂3 approaching an integer from below. The prefactor in the upper bound tends to 1, so limsup_j a_r(j)≤c. This establishes convergence on every fixed ray.

For any ε>0, finitely many mantissas 3^r/2^floor(r log₂3), together with the endpoints 1 and 2, partition [1,2] into intervals with consecutive endpoint ratio at most 1+ε. At octave j, each internal endpoint is 3^r2^(j−floor(r log₂3)) and is a positive integer when j is large. Convergence at this finite set of rays is uniform over its finitely many corresponding endpoints. Every sufficiently large n lies between consecutive such integers u≤n≤v, giving a(u)/(1+ε)≤a(n)≤(1+ε)a(v). Let first n and then ε tend to their limits. Applying the result to the actual Ramsey L would prove convergence of its exponential roots after the two stated premises were proved for that L.

## Independent obstructions under the known numerical constraints

The global numerical surrogates in RamseyRecurrenceObstruction.md and RamseyLexicographicObstruction.md satisfy the exact shifted axes and the elementary monotonicity, Pascal, binomial, fixed-opposite-index additive bonus, cross-doubling, and unrestricted two-color lexicographic inequalities proved there. Neither premise above follows from this numerical package, even if the other premise is granted.

* In the slowly oscillating surrogate in RamseySlowMeshObstruction.md, every fixed-ratio normalized comparison tends to zero, including all the tripling differences in condition 2. The normalized logarithm on dyadic inputs has two accumulation points: log log(2^j)=log j+log log 2, and one can round exponentially growing real phase indices j to integers at vanishing phase error. Thus condition 1 fails even though condition 2 holds.
* A different surrogate keeps the same finite prefix g through 16 and takes, for n≥16, g(n)=g(16)+floor(n s(n))−floor(16 s(16)), where s(n)=7/9+sin(2πlog₂ n)/100. The derivative of x s(x) lies strictly between 0 and 1 since its distance from 7/9 is at most (1+2π/log 2)/100<0.102. The resulting counter is nondecreasing with increments 0 or 1, and s stays between 2/3 and 8/9. This suffices for all the same low-dimensional and tail arguments, including the lexicographic exponent surplus after the bounded prefix correction. As before the diagonal logarithm is n s(n)log(7/4)+O(log n), using the bounded derivative for the fixed shift of 512. Its dyadic normalization converges to (7/9)log(7/4). But already at r=0, the normalized tripling difference tends to sin(2πlog₂3)log(7/4)/100<0, since 3/2<log₂3<2. Condition 2 fails at the first ray, while condition 1 holds.

These are integer arrays with proved numerical recurrences, and are not asserted to be Ramsey numbers of any graph model. The sparse inequalities and dyadic convergence for the actual diagonal Ramsey numbers remain open here. This note is an analytical argument, with no additional Lean receipt claimed.
