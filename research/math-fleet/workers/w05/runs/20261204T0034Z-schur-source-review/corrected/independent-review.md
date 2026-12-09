# Independent review of the hook-normalized identity

Reviewed `algebraic-review.md`, `source-moment-review.md`, and `finite-determinant.md`. The two moment notes share an underlying method. The terminating determinant gives a second proof with no integration. I found no unresolved mathematical step in either method. The common conclusion holds for every partition, including the empty partition, coefficientwise in \(\mathbb Q[a,b][[N^{-1}]]\).

## Analytical proof

* For dimension \(n\), the Jacobian and the squared Vandermonde produce the beta-prime exponent \(-N\) exactly. In the moment determinant the largest scalar power has beta argument \(v_1+n-1=a+\eta_1+n-1\). Hence \(a>n-1\) and \(N>a+n+\eta_1-1\) suffice for every term after expanding the determinants. They also suffice for the normalized high-degree moment used in either remainder bound when applied with that moment's shape.
* The extracted row gamma factors of the second determinant give \(\Gamma(B+i-\eta_i)/\Gamma(B+i)\) with \(B=N-a-n\). Their denominator is \(\prod_{(i,j)\in\eta}(B+i-j)=(B)_{\eta'}\). The first determinant gives \((N)_\eta\), with the opposite sign on contents. The scalar multiplying each polynomial Vandermonde is nonzero because the empty moment integral is positive and the empty row factors and Vandermonde are nonzero.
* Both global Taylor estimates hold. When all \(x_i\le1/2\), bounded derivatives on the compact cube give an order-\(d+1\) remainder along the radial segment. If the maximum exceeds \(1/2\), then \(v=\max_i y_i\ge1\) controls the substituted homogeneous polynomial and the Taylor polynomial is bounded. The one-row Schur polynomial contains the pure powers, hence \(v^{d+1}\le s_{(d+1)}(y)\). Its exact expectation is \(O(N^{-d-1})\) at fixed \(a,n,d\). The other proof's bound by \((\sum_i y_i)^{d+1}\) also works: its Schur expansion is finite and every term has that same order. Neither argument integrates an infinite Schur series term by term.
* For fixed \(d\), the difference between the rational moment and the finite integral of the Taylor polynomial is rational in \(N\). The remainder bound forces the Laurent coefficients through degree \(d\) to agree. Partitions with more than \(n\) rows specialize to zero, precisely as \((n)_\mu\) does. The version taking \(n\ge d\) avoids even this issue. The difference at a given order is one polynomial in \(a,b\), independent of which dimension was used to test it. At every sufficiently large integer \(b=n\), it vanishes on an interval in \(a\). Its coefficients in \(a\) therefore vanish on infinitely many integer \(b\). Uniform-in-\(n\) asymptotic estimates are unnecessary.

## Terminating determinant proof

* With \(a=-m,b=n\), the zero content factors truncate the coefficient sum to \(\mu\subseteq m^n\) before any summation. The shifts \(M=m+n-1\) and \(S=N-n+1\) in the row weight yield the box factors \(-m+j-i\) and \(N+j-i\). All denominators are nonzero in \(\mathbb Q(N)\).
* The same descending order on the selected columns and rows of Cauchy–Binet fixes the relative signs. The empty shape provides the exact normalization determinant. For every row \(s_i=\lambda_i+n-i\) and column \(0\le j<n\), the bound \(m\ge\lambda_1+n-1\) gives \(L=M-s_i-j\ge0\). The terms beyond \(L\) vanish because of the numerator \((-M)_{s_i+l+j}\). Replacing this rising factorial by \((-M)_{s_i+j}(-L)_l\) produces the stated terminating Vandermonde sum, including when its second upper parameter \(s_i-n+1\) is zero or negative.
* The remaining column polynomials have degree at most \(n-1\) in \(s_i\); their coefficient determinant is independent of \(\lambda\) and nonzero at the empty partition. The row-factor denominator after normalization is \(\prod_{(i,j)\in\lambda}(N+m-n+i-j)=(N+m-n)_{\lambda'}\). The finite identity thus has the same shift and transposition as the analytical proof. Its coefficientwise interpolation uses infinitely many permissible \(m\) for each fixed \(n\), then infinitely many \(n\). Dependence of the lower bound on \(m\) upon \(n\) is harmless.

## Support, diagonal division and scope

For a containment failure at row \(k\), the first \(k\) alternant rows vanish on columns \(k,\ldots,n\). For a larger Durfee square in \(\mu\), all \(d_\mu\) high-exponent columns are supported on at most \(d_\lambda\) rows. These arguments prove the claimed vanishing and apply with \(n\) chosen large enough for both shapes. As a separate check, differentiating the Vandermonde contributes \((n-1)p_1\); the Schur numerator's one-box coefficient minus this denominator contribution gives the added box content. Any chain that adds a diagonal box consequently has zero product.

Thus each nonzero term permits division by \((ab)^{d_\lambda}\) inside the coefficient ring. Evaluating the quotient at zero, then using \(H_{\lambda'}=H_\lambda\), gives the corrected denominator \(H_\mu(N)_\mu\). The empty case gives \(1=1\). Against the local source-normalization record, this is the dimension-weighted comparison in equation (30) of the September 2022 preprint. The review establishes an ordinary formal-series result. Questions of pointwise convergence at fixed numerical \(N\), priority, machine formalization and the catalog's exact target require their own evidence.

## Independent exact checks

I enumerated every partition of each rectangle below and obtained its substitution coefficient by going backwards through removable corners, weighting each edge by the removed box's content and dividing by the current size difference from \(\lambda\). This uses neither the alternant determinant nor an integral. Both sides at \(a=-m,b=n\) gave the listed rational value.

| \(\lambda\) | \(m\) | \(n\) | \(N\) | Both sides |
|---|---:|---:|---:|---:|
| \(\varnothing\) | 3 | 3 | 21/2 | 1 |
| (3,1) | 5 | 3 | 17/2 | 28800/52003 |
| (3,3,1,1) | 6 | 4 | 23/2 | 917504/30705345 |
| (1,1,1) | 5 | 3 | 27/4 | −128/559 |
| (4,2) | 6 | 2 | 35/3 | 413343/94644605 |
