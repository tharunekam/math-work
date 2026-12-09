# How much of the full Schur–Cohn form is strictly positive?

For the true matching numerator, all but \(O(k\log(2k))\) eigenvalues of its
real symmetric Schur–Cohn Gram matrix are **strictly positive**, uniformly
over all board dimensions. This includes the possibilities of zeros
exactly on the conjectured circle and of canceled reciprocal pairs.
The estimate improves to \(O_\epsilon(k)\) when both dimensions are at
least \((1+\epsilon)k\), or when one dimension equals \(k\) and the other
is at least \((1+\epsilon)k\). This is a dimension count for the full form.
The independent [initial block theorem](initial-schur-block.md) selects
a particular leading coordinate block on which the form is definite.

Here is a proof of the underlying classical Schur–Cohn inertia formula
which includes all possible degeneracies. For a monic polynomial
\(p(z)=\prod_{i=1}^N(z-\lambda_i)\), put
\(p^\#(z)=\prod_i(1-\bar\lambda_i z)\). The coefficients of
\[
 K_p(z,w)=\frac{p^\#(z)\overline{p^\#(w)}-p(z)\overline{p(w)}}{1-z\bar w}
\]
make up the Hermitian Schur–Cohn matrix, up to simultaneous reversal of
the polynomial basis. For the real matching polynomial this follows
also from the [explicit Gram kernel](SCHUR_GRAM_FRONTIER.md).
Let \(s,e,u\) be the numbers of roots inside, outside, and on the unit
circle, with multiplicities. Remove every unit-circle root and greedily
remove all reciprocal-conjugate exterior/interior pairs
\((\lambda,1/\bar\lambda)\), say \(c\) pairs. Their monic product \(h\)
satisfies \(h^\#=\eta h\) for some scalar \(|\eta|=1\): this holds for
each unit root and paired factor. Hence, with \(p=hf\),
\(K_p(z,w)=h(z)\overline{h(w)}K_f(z,w)\).
Multiplication by a nonzero polynomial on a finite polynomial space is
injective. The kernel coefficient matrix for \(p\) therefore has the
same strict inertia as that for \(f\), with \(\deg h=u+2c\) added
zero directions.

For the remaining \(d=s+e-2c\) roots, call them \(\alpha_1,\ldots,\alpha_d\).
Telescoping the difference of the two products in the kernel gives
\[
 K_f(z,w)=\sum_{j=1}^d(1-|\alpha_j|^2)\,B_j(z)\overline{B_j(w)},\qquad
 B_j(z)=\prod_{i<j}(z-\alpha_i)\prod_{i>j}(1-\bar\alpha_i z).
\]
These polynomials are a basis. In a linear relation evaluate at
\(\alpha_1\): all but the first term vanish, and \(B_1(\alpha_1)\ne0\)
because no reciprocal-conjugate pair remains. Divide by \(z-\alpha_1\)
and iterate, also when roots repeat. The empty tuple produces a zero
form. Thus the exact full inertia, in the order positive, negative, zero,
is \((s-c,e-c,u+2c)\). The same argument applies over complex coordinates
and preserves the inertia of our real symmetric form.

For the matching polynomial the [closed-disk zero count](dyadic-closed-disk-zero-count.md)
bounds \(b=e+u\) by \(O(k\log(2k))\) after reciprocation, including
multiplicity. Since \(c\le e\), there are at most \(e+u+c\le2b\) nonpositive
directions. In the two stated aspect ranges the same proof uses the
[nonsaturated bound](path-count-near-unit.md) or the [saturated boundary
estimate](independent-review/SATURATED_BOUNDARY_ZERO_BUDGET.md). This transfers an actual
matching zero-count theorem to the full Gram form; it does not force
the remaining eigenvalues of that form to be positive.
