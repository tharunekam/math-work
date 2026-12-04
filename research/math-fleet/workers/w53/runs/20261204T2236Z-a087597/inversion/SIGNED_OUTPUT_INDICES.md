# Signed output indices with nonnegative triangular coefficients

The earlier Math04 construction already searches signed output indices and explicitly gives \(1+2X-X^2+2X^3+X^4\). It reconstructs inputs of the form \(T_{P(10^k)/3}\) in the strict degree range \(\deg Q<2\deg P\). Here we classify sparse supports at which the negative coefficient can disappear on forming \(Q=f(f+1)/2\), then apply the fixed-polynomial decision theorem, allowing arbitrary integer triangular inputs and equality of the top degrees. [Math04 construction](https://github.com/tharunekam/math-work/blob/3b8abd80546beb7ad54eab21bf4d2f08e04cfce5/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/inverse-output-construction.md) · [Fixed-polynomial theorem](DECIMAL_INVERSE_RIGIDITY.md)

Throughout, \(f(0)=e\ge0\), the leading coefficient is positive, and exactly one nonconstant coefficient is negative. All other listed nonconstant coefficients are strictly positive. A shape records the exponents of the nonconstant terms and the location of the negative one.

## Four nonconstant terms

There is exactly one shape up to dilation at which \(Q\) can have nonnegative coefficients. It is \(f=e+dX^i-cX^{2i}+bX^{3i}+aX^{4i}\), with \(a,b,c,d>0\).

Indeed, the lowest nonconstant term cannot be negative since its coefficient in \(2Q\) would be its coefficient in \(f\) times \(2e+1\). A negative penultimate coefficient would give a negative coefficient at the second-highest exponent of \(f^2+f\). Thus with four nonconstant terms only the second lowest may be negative. With fewer than four there is no possible shape.

Write the exponents \(i<j<l<u\), with the negative coefficient at \(j\). At exponent \(j\) only \(i+i\) can supply a positive cancelling term, forcing \(j=2i\). At \(u+j\), the only possible positive cancelling term is \(l+l\), forcing \(u+j=2l\). At \(i+j=3i\), only \(l\) or \(u\) can supply a positive term. If \(u=3i\), then \(l=5i/2\). The negative term at \(j+l=9i/2\) then has no positive term at that exponent. Hence \(l=3i,\ u=4i\), as claimed. The previously exhibited Math04 index proves that this shape is attained.

With \(X^i\) treated as the variable, nonnegativity of the coefficients of \(Q\) is equivalent to the four inequalities
\[
d^2\ge(2e+1)c,\qquad (2e+1)b\ge2cd,\qquad ad\ge bc,\qquad b^2\ge2ac .
\]
They test the coefficients at exponents two, three, five and six of \(f^2+f\); all the others are nonnegative by inspection.

The search with \(1\le a,b,c,d\le14,\ 0\le e\le20\) covers 806,736 choices. Exactly 67,380 give nonnegative \(Q\); 24,431 of these pass the input constant-square filter. The remaining 207,147 complete digit paths with square constant and nonzero leading digit are all excluded by the polynomial square tests. The independent verifier evaluated \(5f(10^6)(f(10^6)+1)\) numerically and decoded its balanced-radix coefficients to test the sign of every output coefficient, without using the four inequalities or preselecting constants. The coefficient bound \(5(e+4w)(e+4w+1)<10^6/2\) for this box guarantees unique decoding. It used a separate digit walk on every passing index and a different prime. The two methods give identical counts of nonnegative outputs and complete paths, and each gives zero candidates. In particular no triangular input family exists for any index in this box, with any common positive dilation of its exponents. The fixed-polynomial theorem allows finitely many exceptional integer inputs; the union over dilations is already contained in the undilated family by replacing \(k\) with \(ik\).

- [Convolution search](signed_quartic.py) and [result](signed-quartic-14-20.json), arguments “14 20”.
- [Independent balanced-radix verifier](audit_signed_quartic.py) and [result](signed-quartic-14-20-direct.json), arguments “14 20”.

## Five nonconstant terms

There are exactly eight signed shapes up to common dilation. In the table the coefficients in the last column are ordered by the exponents in the first column. Together with \(e\) they exhibit nonnegative \(Q\), which can be checked by multiplication.

| Exponents | Negative exponent | \(e\) | Signed coefficients |
| --- | --- | --- | --- |
| 1,2,3,4,5 | 2 | 0 | 1,−1,2,1,2 |
| 1,2,3,4,6 | 2 | 0 | 1,−1,2,2,1 |
| 1,2,3,5,6 | 2 | 0 | 1,−1,2,4,4 |
| 2,4,5,6,7 | 4 | 0 | 1,−1,2,2,2 |
| 1,2,3,4,5 | 3 | 0 | 1,1,−1,2,2 |
| 1,2,3,5,7 | 3 | 1 | 1,2,−1,2,2 |
| 1,3,4,5,6 | 4 | 0 | 1,1,−1,2,2 |
| 2,3,4,5,6 | 4 | 0 | 1,1,−1,2,2 |

Here is a finite exact proof of coverage with no upper bound on the exponents. Let \(j\) be the negative exponent and \(A\) the other positive exponents. Every exponent in \(\{j\}\cup(j+A)\) has a strictly negative contribution in \(f^2+f\). Hence every such exponent must coincide with an element of \(A\cup(A+A)\cup\{2j\}\). Write the consecutive positive gaps as variables \(g_1,\ldots,g_5>0\). An exponent is a prefix sum of these variables; every candidate coincidence is consequently a homogeneous integer linear equation. A row with all entries nonnegative or all entries nonpositive and at least one nonzero entry cannot hold, so discard it. For the signs at ranks two and three the remaining numbers of matching choices are respectively \((1,3,4,3,3)\) and \((3,3,4,3,1)\), each in demand order from \(j\) through its sums with the elements of \(A\).

Normalize \(\sum g_i=1\). For each of the 108 linear systems at each rank, intersect the equality subspace and the nonnegative coordinate simplex. All vertices are obtained by setting enough individual gaps equal to zero to complete the affine system to rank five and solving it. This closed bounded polytope contains a point with all gaps strictly positive exactly when for each coordinate some vertex is positive there: take the average of the vertices. In each feasible case the verifier finds a single vertex. Clearing denominators, dividing by the common divisor and forming cumulative sums gives the primitive support. Eight systems at each rank yield four distinct supports at that rank. Together with the witnesses in the table, this proves necessity and sufficiency of the eight shapes for the existence of some choice of coefficients with nonnegative \(Q\). [Exact rational verifier](signed_supports.py) · [All support results](signed-supports.json)


The larger four-term grid \(1\le a,b,c,d\le24,\ 0\le e\le40\) contains 13,602,816 choices. Exactly 1,154,439 have nonnegative \(Q\), and 204,290 of those pass the low-constant filter. The complete search found 4,039,891 admissible signed paths and zero candidate squares, even before applying the leading-length restriction. [Larger result](signed-quartic-24-40.json)

For every one of the eight five-term signed shapes we tested all five coefficient magnitudes from 1 to 5 and constant \(0\le e\le7\). Across 200,000 choices, 14,465 have nonnegative \(Q\). The search covers 764,170 admissible signed paths and finds zero candidate squares. The complete class includes arbitrary common exponent dilations. [Convolution and independent balanced-radix implementations](signed_five_terms.py) · [Convolution result by shape](signed-five-5-7.json) · [Independent result by shape](signed-five-5-7-audit.json)

The [general fixed-output decision program](fixed_output.py) directly tests every compatible polynomial root and the exact leading-length condition of section 5. Its [controls](check_fixed_output.py) include the earlier Math04 signed example, a first-borrow exclusion and an actual positive output \(Q=X/10\), for which it recovers precisely \(P=1-4X,\ L=2k\). Ordinary decimal input, triangularity and output are verified through \(k=50\) in that positive case. [Control result](fixed-output-controls.json)
