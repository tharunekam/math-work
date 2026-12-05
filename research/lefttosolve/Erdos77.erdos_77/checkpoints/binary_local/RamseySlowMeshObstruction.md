# Oscillation on widely separated scales

The global array in `RamseyRecurrenceObstruction.md` and `RamseyLexicographicObstruction.md` admits a slower oscillation with the same limiting roots. In this variant every pair of nearby multiplicative scales has asymptotically identical normalized logarithms. Even unrestricted additive-index multiplicativity with a sublinear logarithmic error is compatible with both limiting values.

Let s(x)=7/9+(1/9)sin(log log x) for x≥16, and H(x)=x s(x). Retain the original active-step function through 16. For integer n≥16 replace it by

    g_s(n)=g(16)+⌊H(n)⌋−⌊H(16)⌋.

The derivative H'(x)=s(x)+cos(log log x)/(9 log x) lies strictly between 0 and 1 throughout this range. Hence the modified active counter is nondecreasing and each step is 0 or 1. Also g_s(n)=n s(n)+O(1), with the error bounded by 17 directly from the initial offset.

Use h(n)=A(g_s(n)) in exactly the same array. All low-dimensional Pascal computations through d=15 are unchanged. Beyond 15 the previous argument uses only monotonicity and the step ratio 4h(d)≤7h(d−1). The global bonus and doubling arguments use only monotonicity. In the lexicographic-product proof the bounds on g_s have a possible error 17 on each of three terms; the formerly established exponent surplus greater than 300 remains greater than 249, still much larger than needed. Thus all the original all-index inequalities hold simultaneously for the modified array.

## The mesh and the two endpoints

Write L(n)=log T(n,n). The old estimate log A(t)=t log(7/4)+O(1), the constant shift 512, and the bounded derivative of H give

    L(n)=n s(n)log(7/4)+O(log n).

The liminf and limsup of the roots are (7/4)^(2/3) and (7/4)^(8/9). Both are attained as subsequential limits even if n must be a perfect square. For the upper subsequence take the square of the integer part of exp(exp(π/2+2πj)/2); use 3π/2+2πj for the lower subsequence. Taking the integer part before squaring changes the double logarithm by a quantity tending to zero.

For each fixed C≥1 the difference |L(m)/m−L(n)/n| tends uniformly to zero over n≤m≤Cn as n→∞. Indeed |s(m)−s(n)|≤log(1+log C/log n)/9. The model therefore allows distinct values on widely separated squares even though all bounded-ratio comparisons become asymptotically flat.

## A uniform logarithmic defect

For positive m,n, put N=m+n. The same example satisfies

    |L(N)−L(m)−L(n)| = O(N/log N)

with a constant independent of the two indices. To see this, apply the approximation to L. For t equal to m or n and t≥√N,

    |s(N)−s(t)| ≤ [2/(9 log N)] log(N/t).

This follows from the Lipschitz bound for sine and the lower bound on log t. Summing t log(N/t) over the two parts gives at most N log 2 by the binary entropy bound. Each part t<√N contributes O(√N) by boundedness, including the finitely many initial indices. The three logarithmic error terms in L are O(log N). Together these give the stated estimate.

The defect estimate is two-sided. Thus a route to the actual Ramsey limit that only establishes an error of this order still needs an additional graph-specific property. A summable improvement would suffice under a two-sided bound. For example, suppose a numerical log sequence K satisfies |K(m+n)−K(m)−K(n)|≤C(m+n)/log^(1+ε)(m+n) for sufficiently large sums and some ε>0. For fixed t the sequence 2^(−j) K(2^j t) is Cauchy by telescoping the dyadic defects. Denote its limit by A(t). Sending j to infinity in the defect at (2^j m,2^j n) gives A(m+n)=A(m)+A(n), hence A(t)=tA(1). The tail estimate of the same telescoping series gives |K(t)/t−A(1)|=O(log^(−ε)t). This is a sufficient numerical target. No such estimate for the actual Ramsey numbers has been proved here.

The exponential adjacent-increment conclusion persists in the slow variant. The two diagonal points (n+1,n) and (n,n) have identical weight h(n−512) and increasing quadratic prefactors, so their absolute difference grows faster than any polynomial while their ratio tends to one.
