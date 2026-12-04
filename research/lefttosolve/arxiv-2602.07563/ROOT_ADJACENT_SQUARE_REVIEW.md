# Independent sign, denominator and residue review: first positive square zero

For the physical normalization u=z/k the cleared square denominator has
one factor for each a,b≥0 with a+b<k. At u=1+v this factor is
ab−k(k−a−b)v. Exactly 2k−1 factors vanish at v=0. Among the factors
with ab>0 the first positive pole offset is v₂=1/[k(k−2)] at (a,b)=(1,1),
uniquely. This follows by increasing either positive integer index.
It also follows directly from the finite-queue pivots whose first positive
zero is attained at i=k−1, d=1. There are no cleared-denominator zeros
in 0<v<v₂. This point is essential for interpreting a sign change as a
genuine zero rather than a removable common factor.

To independently derive the sign on approach to the second pole, fix v=v₂
in rows i≤k−2. At d=1 their pivot is −(k−1)(k−1−i)/i. Expanding the
first-column scalar recurrence from its zero boundary, the finite input
into the (k−1,1) pivot is

    b=(1/k)∑_{h=0}^{k−2}(k−1−h) binom(k−2,h)(−1/(k−1))^h.

The binomial theorem and its derivative give b=((k−2)/(k−1))^(k−2)>0.
In the last row x(k−1,1)=(k−2)(v−v₂)/[(k−1)v], so this component has
residue b v₂ (k−1)/(k−2). The last-row subsequent pivots at v₂ are
1−d, nonzero. Thus the residue of component d≥1 is the first-component
residue times (−1)^(d−1)binom(k−2,d−1)/k^(d−1). Summing those binomial
coefficients multiplies by ((k−1)/k)^(k−2). The resulting real residue
of S is v₂(k−1)/(k−2) ((k−2)/k)^(k−2)>0, hence S→−∞ from the left.
At v↓0 the fixed finite triangular sum S→1. IVT produces a zero before
v₂. The terminal normalization factor is nonzero there.

For 0<u<1 the actual MGF is strictly positive and every denominator
factor is positive. At u=1, the exact pole order of the transform is
2k−1 since S→1 and the standard scalar prefactor is nonzero. That is
also the order of vanishing of the cleared denominator. Therefore the
cleared numerator is nonzero at u=1. The independently established
bilateral complex cap implies that the first positive cleared-numerator
zero lies strictly above 1+5/[14k(k−1)]. Together the lower and upper
bounds prove r_k−1=Θ(k⁻²) and give a genuine sharpness obstruction to
any fixed enlargement uniform in k. They do not exclude earlier complex
zeros in other parts of the conjectured disk and they do not extend
the physical moment integral through its real pole. The residue also
gives k² Res(S;1+v₂)→exp(−2).

As a guard against indexing and sign mistakes, the adjacent script
tests the explicit cleared denominators, scalar pivots, finite recurrence
residue, propagated binomial multipliers and complex-cap induction for
all ranks 3 through 65 using Python Fractions. The all-rank conclusion
uses the foregoing symbolic proof, not extrapolation from the checks.
