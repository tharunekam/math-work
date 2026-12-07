# The sharp size of the single-site exclusion set for every B_h

Let A be an m-point B_h set in the natural numbers, where equality of h-fold sums with repetition implies equality of the two multisets. Include a member of A in its exclusion set together with every fresh integer x for which adjoining x destroys B_h. The largest possible exclusion-set size is

\[
 S_h(m)=\sum_{j=1}^h c_{h,j}\binom mj\binom{m+j-1}{j-1},
 \qquad c_{h,j}=\#\{E\subseteq\{1,\ldots,h\}: |E|=j,\ \gcd(E)=1\}.
\]

This is an odd polynomial in m with leading coefficient \(1/(h!(h-1)!)\). In particular
\[
 S_1(m)=m,\qquad S_2(m)=(m^3+m)/2,\qquad
 S_3(m)=(m^5+13m^3-2m)/12 .
\]
Subtract m to count just the fresh excluded sites. The count is attained by an actual finite B_h row at every h,m≥1. The placement and diameter of that row are unrestricted.

## Reduction to primitive integer coefficients

Write the old sites as \(a_1,\ldots,a_m\). If adjoining a fresh x causes a collision, cancel common terms on both sides, orient the equation to put the remaining k copies of x on the left, and cancel all common old sites. A B_h old set has unique shorter equal-cardinality sums as well, by padding, so k is positive. The resulting identity is
\[
 kx=\sum_i c_i a_i,\qquad
 p=\sum_i(c_i)_+\le h,\qquad q=\sum_i(-c_i)_+<p,\qquad k=p-q.
\]
Divide all coefficients by their greatest common divisor. Since k is their sum, the new denominator is integral and the resulting vector is primitive. Conversely, any primitive vector with p≤h and q<p gives a rational affine expression for x. If its value is integral, nonnegative and fresh, placing k copies of x on the lower side gives two distinct p-term multisets of equal sum. Padding extends the collision to h terms. A coordinate projection gives the corresponding old site. Distinct primitive vectors under this orientation give distinct rational affine forms.

All these forms can be realized simultaneously without any identifications. Put \(D=\operatorname{lcm}(1,\ldots,h)\) and let \(B>D(2h-1)+h\) be an integer radix. Choose \(T> D(h-1)B^{m-1}\) and take \(a_i=T+D B^{i-1}\). This is B_h since B exceeds the digit multiplicities. Every form is an integer \(T+\sum_i v_i B^{i-1}\), where \(v_i=Dc_i/k\) is integral. Its total negative magnitude is at most D(h−1), so the chosen T makes every output positive. Distinct forms produce distinct integers: each difference of digit coefficients has absolute value at most D(2h−1)<B, and reduction modulo B followed by division separates successive digits. Thus it suffices to count the primitive vectors.

## Counting the unreduced vectors

Write \(T_H(m)\) for the number of integral \(c\in\mathbb Z^m\) with \(p\le H\) and \(q<p\), without imposing primitivity. Define \(L_H(d)\) as the number of zero-sum integer vectors on d+1 coordinates with total positive part at most H. Appending the coordinate q−p sends any c with both p,q≤H bijectively to one of these zero-sum vectors on m+1 coordinates. Vectors with p=q are counted by \(L_H(m-1)\). Negation exchanges the two strict signs. Hence
\[
 T_H(m)=\tfrac12(L_H(m)-L_H(m-1)).
\]

For completeness, the ball count is
\[
 L_H(d)=\sum_{j\ge0}\binom dj\binom{d+j}j\binom Hj .
\]
To see this, count pairs of weak compositions of the same integer n on d+1 coordinates. There are \(\binom{n+d}d^2\) pairs. Removing their coordinatewise common part gives a zero-sum vector of positive mass t, and the common part is an arbitrary weak composition of n−t. If \(A_t\) counts exactly mass t, the generating series obeys
\[
 \sum_{n\ge0}\binom{n+d}d^2 z^n=(1-z)^{-(d+1)}\sum_{t\ge0}A_tz^t .
\]
The generating series for \(L_H(d)\) is therefore \((1-z)^d\) times the series on the left. Count ordered pairs of d-subsets of a set with n+d elements by their union size d+j. This gives
\[
 \binom{n+d}d^2=\sum_j\binom{n+d}{d+j}\binom{d+j}{j}\binom dj .
\]
Summing in n sends the first factor on the right to \(z^j(1-z)^{-(d+j+1)}\). Multiplying by \((1-z)^d\) and extracting the coefficient of \(z^H\) proves the formula.

Subtract the ball counts in adjacent dimensions. Half of the difference of the j-th coefficients, for j≥1, is
\[
 \tfrac12\left[\binom mj\binom{m+j}j-\binom{m-1}j\binom{m+j-1}j\right]
 =\binom mj\binom{m+j-1}{j-1}.
\]
The constant terms cancel. This yields the displayed formula for the unreduced count with coefficients \(\binom Hj\).

## Primitivity and parity

The gcd of a nonzero vector counted by \(T_H(m)\) is between one and H. Requiring it to be primitive therefore gives
\[
 S_h(m)=\sum_{d=1}^h\mu(d) T_{\lfloor h/d\rfloor}(m).
\]
For each j, the resulting coefficient is \(\sum_d\mu(d)\binom{\lfloor h/d\rfloor}j\). This counts precisely the j-subsets of [1,h] with gcd one by the same inclusion–exclusion. Finally,
\[
 \binom mj\binom{m+j-1}{j-1}
 =\frac{m\prod_{i=1}^{j-1}(m^2-i^2)}{j!(j-1)!}.
\]
Each term is odd as a polynomial in m; the degree 2h−1 term has coefficient \(1/(h!(h-1)!)\) because the unique h-subset has gcd one.

## Uniform deadline consequence

Every coordinatewise minimal normalized n-site B_h row has largest site at most \(S_h(n-1)\). Delete its last site z. If any smaller nonnegative integer were both absent and admissible relative to the remaining n−1 sites, reinserting it in sorted position would give a strictly better row. All z integers below the last site are consequently excluded. This conclusion bounds every Pareto row. Exact attainment of the exclusion count for unconstrained old sites does not assert exact attainment of the Pareto horizon.

The direct ternary classification, including its support multiplicities and concrete radix examples, is in SharpIndividualSaturationCount.md.
