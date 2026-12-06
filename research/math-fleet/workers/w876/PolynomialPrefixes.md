# A power-saving prefix bound for the polynomial parabola

Let \(p\) be an odd prime, \(K=\mathbb F_p(T)\) and \(\Gamma=\{(x,x^2):x\in K\}\). For **every** finite affine \(\mathbb F_p\)-subspace \(H\subset K^2\) of dimension \(m\),
\[
                 |H\cap\Gamma|\ll_p p^{4m/9}.
\]
The constant is independent of the degree and denominators of the rational functions and of the placement or orientation of \(H\). The result also holds in \(\mathbb F_p[T]^2\). It concerns the rational function field with constant field \(\mathbb F_p\). In a field containing arbitrarily large finite subfields, their square planes have as many as \(p^{m/2}\) parabola points.

Shift the parameter by an element \(a\) of the first-coordinate projection of \(H\). The inverse of \((x,y)\mapsto(a+x,a^2+2ax+y)\) preserves the parabola. We may assume the projection is a linear space \(V\) of dimension \(n\); write \(W=\{z:(0,z)\in H-H\}\) and \(w=\dim W=m-n\). There are a linear map \(L:V\to K\) and a constant \(b\) such that the accepted parameters are exactly
\[
             A=\{x\in V:x^2-L(x)-b\in W\}.
\]
Use degree at infinity, \(\deg(f/g)=\deg f-\deg g\). A finite-dimensional space of rational functions has a basis with distinct degrees. One may clear a common denominator and eliminate leading coefficients. Every nonzero element's degree equals a basis degree. Write \(d_1<\cdots<d_n\) for the degrees of \(V\).

## Many parameters force vertical dimensions

If \(|A|\ge p^{n-k}\), where \(0\le k\le n\) is an integer and \(n>2k+1\), then
\[
                        w\ge2n-6k-1.                       \tag{1}
\]
Trim to exactly \(p^{n-k}\) parameters, and for each \(d\in V\) write \(s_d=|A\cap(A-d)|\) for this trimmed set. Choose the span \(U\) of the first \(k+1\) basis elements. Counting ordered pairs in each coset and applying Cauchy–Schwarz gives
\[
 \sum_{d\in U}s_d\ge |A|^2p^{k+1-n}.
\]
Removing the diagonal and averaging yields a nonzero \(d\in U\) with \(s_d\ge(1-1/p)p^{n-2k}\). At the opposite end, consider the span of the lowest \(n-k-1\) pivots. From each mark at most \(p^{n-k-1}=|A|/p\) marks give a difference in that span. Averaging the remaining ordered pairs yields an \(e\) outside it with \(s_e\ge(1-1/p)p^{n-2k}\). Thus \(\deg d\) lies among the lowest \(k+1\) pivots and \(\deg e\) among the highest \(k+1\).

At fixed horizontal difference \(d\), the vertical differences have the form \(2dx+d^2\). Subtract one such graph difference from all the others. The resulting \(s_d\) distinct values belong to \(W\cap dV\), so \(\dim(W\cap dV)\ge n-2k\) because \(p>2\). The same holds with \(eV\).

Put \(D=\{d_1,\ldots,d_n\}\) and \(g=\deg e-\deg d>0\). The dimension of \(dV\cap eV\) is at most the overlap of their degree sets. An overlap corresponds to \(z,z+g\in D\). Either \(z\le\deg d\), with at most \(k+1\) choices, or \(z+g>\deg e\), with at most \(k\) choices. Subtracting this overlap in the dimension formula proves (1).

In particular, for every nonempty intersection of size \(s\),
\[
              \log_p s\le (m+3n+8)/6.                    \tag{2}
\]
Take \(k=\lceil n-\log_p s\rceil\). When \(n>2k+1\), (1) gives \(m\ge3n-6k-1\). When \(n\le2k+1\), the elementary bound \(m\ge n\) gives \(m\ge3n-6k-2\) as well.

## A second bound from adjacent basis degrees

Take a basis \(v_i\) of \(V\) with the indicated degrees and use variables \(X_i\) for the coefficients of \(x=\sum_i X_i v_i\). For every integer \(h\) absent from the pivot degrees of \(W\), there is a linear functional \(\ell_h\) annihilating \(W\) that vanishes on functions of degree less than \(h\) and extracts the leading coefficient on functions of degree exactly \(h\). To construct it, successively eliminate all \(W\)-pivots above \(h\) from the Laurent expansion at infinity using a normalized basis of \(W\), then read the coefficient of \(T^h\). For a pivot above \(h\), subtract its basis vector multiplied by the current coefficient at that pivot, in descending order. These are finite linear operations on the space of functions under consideration.

The polynomial \(\ell_h(x^2-L(x)-b)\) vanishes on every solution. Order monomials first by total degree, then by the negative sum of pivot degrees weighted by the exponents, then by the negative sum of their squares weighted by the exponents. Break remaining ties lexicographically. This is a multiplicative well-order because each total degree contains finitely many monomials. The leading monomial is the greatest in this order.

* For \(h=2d_i\) the leading monomial is \(X_i^2\). Among the surviving quadratic terms, the smallest possible sum of pivot degrees is \(h\). Among pairs with sum \(h\), the pair \((d_i,d_i)\) uniquely minimizes the sum of squares of their degrees.
* For \(h=d_i+d_{i+1}\), the leading monomial is \(X_i X_{i+1}\). These two adjacent pivots form the closest pair among all pairs with that sum. Its coefficient is twice the product of their nonzero leading coefficients.

The \(2n-1\) indices listed in these two rules strictly interleave, so at most \(w\) are missing due to pivots of \(W\). In addition each \(X_i^p-X_i\) vanishes on the solutions. Reduction by the displayed polynomials expresses every polynomial function on the solutions as a linear combination of monomials avoiding their leading monomials as divisors. The dimension of the space of functions on the solution set equals its cardinality: the polynomials \(\prod_i(1-(X_i-a_i)^{p-1})\) interpolate each point indicator. Thus counting the surviving monomials bounds \(|A|\).

With all square and adjacent-product constraints present, the surviving monomials correspond to independent subsets of a path with \(n\) vertices, numbering \(F_{n+2}\) for \(F_0=0,F_1=1\). First open any missing adjacent-product constraints while all vertices still have exponents zero or one. Opening one edge multiplies the count by at most \(4/3\). Each new binary assignment with endpoints 11 gives three distinct old assignments by replacing them by 00, 01 or 10, and assignments differing elsewhere have disjoint images. Next open the missing square constraints, allowing exponents up to \(p-1\). At most half of the current assignments use the vertex, since erasing its unit exponent injects those assignments into the rest. The count increases by a factor at most \(1+(p-2)/2=p/2\) for each such vertex. Since \(p/2\ge4/3\),
\[
          |A|\le F_{n+2}(p/2)^w\le 2\varphi^n(p/2)^{m-n},
          \qquad \varphi=(1+\sqrt5)/2.                    \tag{3}
\]
This also holds for the zero-dimensional parameter space.

## Combining the bounds and interpreting the result

If \(n\le5m/9\), (2) gives the claimed exponent \(4/9\). If \(n\ge5m/9\) and \(p\ge5\), then \(\varphi<p/2\) and (3) gives \(|A|\le2\varphi^{5m/9}(p/2)^{4m/9}\le2p^{4m/9}\), since \(\varphi^5<2^4\). For \(p=3\), (3) gives \(|A|\le2\varphi^m\le2\cdot3^{4m/9}\), since \(3/2<\varphi\) and \(\varphi^9<3^4\).

Let a faithful joint \(\mathbb F_p\)-linear labeling map \(K^2\) into the direct sum of copies of \(\mathbb F_p\) indexed by the nonnegative digit positions. The inverse image of the vectors supported on positions \(0,\ldots,m-1\) is a linear subspace of dimension at most \(m\). If digits are written as integers in base \(B\ge p\), the number of selected marks below \(B^m\) is at most \(O_p(p^{4m/9})\). Monotonicity gives \(A(x)=O_{p,B}(x^{(4/9)\log_B p})\) at every integer cutoff. This upper bound even allows arbitrary thinning or carries in pair sums. The restriction is faithful linear digit labeling of the polynomial graph. The argument does not classify nonlinear encodings or imply an upper bound for general integer Sidon sets.

The classical finite-field parabola and its distinct-difference calculation are described by [Cilleruelo](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/finite%20fields.pdf). The separate subfield-coset argument and its exact finite-field tower examples appear in `ParabolaPrefixes.md`.


## Finite checks

`python3 PolynomialPrefixes.py` enumerates all parameter choices in 45 polynomial spaces over \(\mathbb F_3,\mathbb F_5,\mathbb F_7\). It checks the actual leading quadratic terms of 143 eligible equations after row reduction and compares every resulting graph intersection against the finite monomial bound. A separate 729-point nonlinear sample in a seven-dimensional parameter space tests the two popular fibers and computes the dimension of their multiplication-space intersection by Gaussian elimination.
