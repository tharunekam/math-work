# The algebraic degree of a ternary signed displacement map

Let $V$ be a finite-dimensional vector space over (\mathbb F_3). Write (D(d)) for the displacement attached to a nonzero difference (d). The ternary signed Steiner model has (D(-d)=D(d)). A long orbit with signed total (t=D(d)
e0) consists of the six differences (\pm d,\pm(d+t),\pm(d-t)), all with total (t). A short difference has total zero. We use the extension (D(0)=0) when discussing the unique reduced polynomial on the whole space.

## The 24 original labels

On bare specimen 323, if an (\mathbb F_3)-linear functional (\lambda: V\to\mathbb F_3) and a scalar polynomial (P) of total degree at most three agree as (P(x)=\lambda(D(x))) on the 24 projective axes below and their negatives, then (\lambda=0). The entries in each row are successive points in a fibre parallel to (e=(1,0,0,0,0,0,0)). Labels encode ternary coordinates with the least significant digit first.

| Physical differences | Signed outputs in order | Vector sum |
| --- | --- | ---: |
| 3, 4, 5 | 1856, 734, 32 | 348 |
| 9, 10, 11 | 1842, 92, 254 | 2185 |
| 15, 16, 17 | 255, 377, 742 | 1335 |
| 27, 28, 29 | 32, 108, 392 | 448 |
| 33, 34, 35 | 393, 32, 112 | 444 |
| 45, 46, 47 | 281, 1788, 765 | 647 |
| 81, 82, 83 | 810, 92, 108 | 767 |
| 99, 100, 101 | 92, 1925, 453 | 2107 |

To prove this, replace (P(x)) by (G(x)=(P(x)+P(-x))/2). The new polynomial has the same prescribed values, and keeping only its even monomials gives (G(x)=c+Q(x)) with (Q) homogeneous quadratic. For any (x), expand

$$
G(x)+G(x+e)+G(x-e)=2Q(e).
$$

Consequently (\lambda) takes the same value on all eight vector sums. Subtract the first sum from each of the other seven. Their coordinate rows, in the order displayed, are

$$
M=\begin{pmatrix}
1&0&0&2&1&1&2\\
0&2&2&1&0&1&1\\
1&0&2&1&1&0&0\\
0&2&2&1&1&0&0\\
2&0&0&2&0&1&0\\
2&1&2&1&2&2&1\\
1&1&1&0&1&1&2
\end{pmatrix}.
$$

Its determinant equals 2 in (\mathbb F_3). The seven differences span (V), proving the assertion. No value at the zero vector is used. The receipt supplies an explicit inverse. As a separate check, among all 2,187 linear functionals only zero is constant on these eight vector sums. On all 109 original labels, the matrix of one constant and 28 quadratic monomials has rank 29, and appending the seven signed output coordinates raises its rank to 36.

## Every 27-point vector host has exact degree four

Let (H\cong\mathbb F_3^3) be one of the classified regular vector hosts. It has four short projective directions and three long orbits. Write (t_1,t_2,t_3in H) for their signed outputs. The three vectors form a basis of (H). On these vectors the signed map permutes (t_1,t_2,t_3) in one cycle. The archived classification exhausts all 3,744 signed tables. The accompanying verifier checks independence and the cycle on every table. The following conclusion applies to all those tables, including ones occurring away from the initial marked structure.

**Theorem.** For every nonzero linear functional (\lambda:H\to\mathbb F_3), the scalar function (f=\lambda\circ D), extended by (f(0)=0), has algebraic degree exactly four. Every polynomial agreeing with (f) on all 26 nonzero vectors has total degree at least four.

For the lower bound, suppose a polynomial of degree at most three agrees off zero and take its even part (c+Q). In (H), the sum of any polynomial of degree below six is zero. Each monomial of total degree below six has at least one exponent zero or one, and the sum of the corresponding coordinate powers over (\mathbb F_3) vanishes. The 26 prescribed values of (f) also sum to zero because each long signed output is taken six times. It follows that (c=0), including when the proposed predictor was given only away from zero.

For a long direction (d) with signed sum (t), the three values (Q(d),Q(d+t),Q(d-t)) coincide. The polarization identity yields

$$
2Q(t)=Q(d+t)+Q(d-t)-2Q(d)=0.
$$

The argument applies to all three (t_i). Thus (\lambda(D(t_i))=0) for (i=1,2,3). The vectors (D(t_i)) are the same three basis vectors in cyclic order, forcing (\lambda=0). This contradicts the hypothesis.

For the upper bound, use the unique polynomial representative with each of its three variable exponents at most two. Existence and uniqueness follow by successively interpolating a function on the three field elements in each variable. Since (f(-x)=f(x)), its odd-total-degree coefficients vanish. Summing the representative over all 27 vectors isolates the coefficient of (X_1^2X_2^2X_3^2), multiplied by ((\sum_{ain\mathbb F_3}a^2)^3=2). The sum of the values is zero, so this coefficient vanishes. The remaining degrees are at most four. Direct multivariate interpolation in the verifier gives degree four in all (3,744\cdot26=97,344) nonzero scalar components.

## Consequence in dimension seven

In the regular 2,187-point translation model, the 981 long projective directions lie in the 109 vector hosts. A hyperplane of (V\cong\mathbb F_3^7) has only ((3^6-1)/2=364) projective directions. Therefore every nonzero functional is nonzero on at least one vector host, and the exact local law supplies the global lower bound four on its signed scalar displacement degree.

For the natural zero extension the global degree is at most twelve. Each long orbit still contributes six equal signed values, so the sum of the scalar values over (V) is zero. This excludes the unique top reduced monomial (\prod_{j=1}^7 X_j^2) of degree fourteen. Evenness excludes degree thirteen. These bounds concern a necessary feature of a putative completion. Existence of a completion remains open.

The 24-label proof is independent of the host classification. The local exact-degree result uses the classified geometry. The dimension-seven corollary uses the coverage of nonshort axes by vector hosts. None of these statements requires the large previously excluded signed-cell mask.

[Initial catalogue](https://github.com/tharunekam/math-work/commit/b64214ec2bc8459016e98b38bdd3a4be5cb333ce) · [Exhaustive vector-host classification](https://github.com/tharunekam/math-work/commit/27522cbf7d0a2620363282caf70daaa10366e8c8) · [Exact degree verifier](https://github.com/tharunekam/math-work/commit/2d0c966d22fa34853aba8aa17c0c3224dcda2ec2) · [Arithmetic receipt and inverse matrix](https://github.com/tharunekam/math-work/commit/f0a7380361b8cf9c6a950965a6fcc431fded637d)
