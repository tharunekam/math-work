# A common random intercept gives a uniform modular collision bound

Let \(A=(a_i)\) be an ordinary \(B_3\) row of distinct nonnegative integers. Choose \(\alpha\) uniformly on a fixed interval \([a,b]\), \(3\le a<b\), and independently choose \(\beta\) uniformly on \([0,1)\). Put \(b_i=\lfloor\alpha a_i+\beta\rfloor\). Every parameter pair preserves ordinary \(B_3\). An equality of two rounded triple sums forces the original integer sums to differ by strictly less than \(3/\alpha\), since the two common intercept contributions cancel. The row stays strictly increasing.

For arbitrary finitely supported complex coefficients \(c_i\), with \(W=\sum_i|c_i|^2\), every integer \(q\ge2\) satisfies
\[
 {\mathbb E}_{\alpha,\beta}\frac1q
 \sum_{u=1}^{q-1}\left|\sum_i c_i e(u b_i/q)\right|^6
 \le C_{a,b} W^3. \tag{1}
\]
Here \(e(t)=\exp(2\pi i t)\). The same constant works at every modulus, every height and every number of sites. Averaging includes characters of nonprimitive order. The principal character is omitted exactly.

## A collision estimate at the natural number of records

Fix \(1\le k\le3\), signs \(\sigma_j\), and arbitrary finite role sets \(J_j\). They may overlap. Put \(M=\prod_j |J_j|\) and count ordered tuples with sum \(\sum_j\sigma_j b_{i_j}\equiv r\pmod q\), writing \(R_q(r)\) for the count. Then
\[
 {\mathbb E}\sum_{r\bmod q}(R_q(r)-M/q)^2\le C'_{a,b}M,\qquad
 {\mathbb E}\sum_{r\bmod q}R_q(r)^2=M^2/q+O_{a,b}(M). \tag{2}
\]
The difference in the second formula is nonnegative. A uniformly sampled ordered tuple has expected total variation distance from the uniform residue law at most \(\frac12\sqrt{C' q/M}\), where the expectation concerns the variation distance conditional on the chosen row. The expected fraction of empty cells is at most \(C'q/M\). Thus every prescribed \(q=o(M)\) gives vanishing variation and empty fraction for the random row, without logarithmic separation. For three disjoint roles the signed integer labels themselves are distinct by \(B_3\) and cancellation, so the statement also applies to the uniform distribution on an actual set of \(M\) integers.

For a single role set of \(s\) sites repeated three times with positive signs, the unmodded number of ordered collision pairs is exactly \(6s^3-9s^2+4s\). The contributions of triples with three distinct sites, precisely two equal sites and all equal sites are \(36\binom{s}{3}\), \(9s(s-1)\) and \(s\). For any fixed finite row and sufficiently large \(q\), the integer and modular collision counts coincide for all parameters in the bounded rectangle. Subtracting \(s^6/q\) shows that the order \(M=s^3\) of the error in (2) is necessary.

## Sixth moment

Write \(S(x)=\sum_i c_i e(a_i x)\). Integer orthogonality and \(B_3\) give \(\int_0^1|S|^6\le6W^3\), since each ordered triple matches at most six permutations with the same product of coefficient magnitudes. Represent \(u/q\) by \(\theta\in[-1/2,1/2]\). For fixed slope the periodic function of the intercept
\[
 e(-\theta\beta)\sum_i c_i e(\theta\lfloor\alpha a_i+\beta\rfloor)
\]
has coefficient at integer \(t\) equal to \(d_t(\theta)S((t+\theta)\alpha)\). Indeed \(d_t\) is the Fourier coefficient of \(v\mapsto e(-\theta\{v\})\). It has \(|d_0|\le1\) and \(|d_t|\le 1/(\pi|t+\theta|)\ll1/|t|\) for \(t\ne0\). Boundary values on a null set of intercepts leave these identities intact.

Apply the inverse Hausdorff–Young inequality in \(\beta\), with coefficient exponent \(6/5\). For the nonzero coefficients use the mixed-norm inequality
\[
 \left\|\left(\sum_t|G_t|^{6/5}\right)^{5/6}\right\|_{L^6(\alpha,\theta)}
 \le\left(\sum_t\|G_t\|_{L^6(\alpha,\theta)}^{6/5}\right)^{5/6}.
\]
Here \(\theta\) carries mass \(1/q\) at each nonprincipal character. For \(t\ne0\), \(|t+\theta|\ge1/2\). Change variables in the slope integral, then cover the resulting interval by whole periods. This gives a bound \(C_{a,b}\sqrt W\) for each raw sixth norm, uniformly in \(t,\theta\). The \(6/5\) powers of \(1/|t|\) are summable. Inverse Hausdorff–Young applies by approximation in coefficient space and uniqueness of Fourier coefficients.

For \(t=0\) it is important to average over characters before bounding the slope integral. For \(1\le u\le q/2\), the substitution \(x=u\alpha/q\) gives the positive-frequency contribution
\[
 {1\over b-a}\int_0^{b/2}|S(x)|^6
 \sum_{\substack{1\le u\le q/2\\qx/b\le u\le qx/a}}\frac1u\,dx.
\]
The inner sum is bounded by \(1+\log(b/a)\), including intervals beginning below 1. Negative representatives are treated on \([-b/2,0]\); when \(q\) is even its endpoint is counted only once. Periodicity bounds the integral by \(C_{a,b}W^3\). This proves (1). Only positivity of \(a\) is needed for the estimate, while \(a\ge3\) supplies the arithmetic preservation.

For (2), use cyclic Parseval after removing the principal term. In the joint measure of slopes, intercepts and nonprincipal characters, Hölder bounds the integral of \(\prod_{j=1}^k|S_j|^2\) by the product of the \(k\) sixth norms squared, using the constant function for residual exponents when \(k<3\). Each \(W_j=|J_j|\). The same argument for complex product weights has upper bound \(C'\prod_j W_j\), with the constant term given by the product of the role-weight sums. Cauchy–Schwarz gives the total variation bound. Every empty cell contributes \((M/q)^2\) to the squared discrepancy.

## One row at all prescribed scales

For arbitrary moving rank intervals \(I_j\subseteq[1,N_j]\), set \(P=\prod_j N_j\), \(M_I=\prod_j|I_j|\). The stronger simultaneous finite estimate is
\[
 {\mathbb E}\sup_{I_1,\ldots,I_k}
 \sum_{r\bmod q}|R_{q,I}(r)-M_I/q|^2\le C_k P. \tag{3}
\]
The supremum sits outside the sum over cells. In the joint sixth norm at a single scale \(N\), decompose every interval into at most two dyadic blocks at each length. For a level with \(2^j\) blocks of length at most \(2N/2^j\), (1) bounds the sixth norm of the level maximum by \(C\sqrt N\,2^{-j/3}\). Summing these norms proves the interval maximal bound without a logarithmic loss. Moving the supremum inside the character sum as an upper bound and applying product Hölder proves (3).

Take any predetermined sequence of modulus and rank-scale tests, possibly using unrelated moduli \(q_v\) and scales \(P_v=\prod_j N_{v,j}\). If \(\sum_v q_v/P_v<\infty\), almost every single parameter pair has relative root-mean-square error tending to zero along all these tests, uniformly over role intervals of lengths at least a fixed proportion of their respective scales. In fact the sum of the squared relative errors is finite by (3) and Tonelli. The comparison is to the cell mean \(M_I/q_v\). For three comparable dyadic rank scales one can take, for example, any prescribed \(q_v\le 2^{3v}/(1+v)^{1+\delta}\), \(\delta>0\). One can also use a whole prescribed family at each scale whenever its sum of \(q/P\) over all tests converges.

A counterexample to Erdős 41 with \(a_i\le D i^3\) would therefore have a representative with this simultaneous property and cubic price at most \((3+\epsilon)D\) for every fixed \(\epsilon>0\). Restrict the slope to a positive interval inside \((3,3+\epsilon/2)\) and the intercept to \(0\le\beta<\min(1,\epsilon/2)\). Almost-sure assertions survive that restriction; at \(a_i\ge1\) it gives \(b_i\le(3+\epsilon)a_i\), and \(a_i=0\) gives \(b_i=0\). The coefficient \(D\) remains arbitrary.

## Exact finite arithmetic

For rational slope endpoints, the parameter rectangle is cut by the finitely many straight lines \(a_i\alpha+\beta=m\) that meet it. The rounded row is constant on each open polygonal cell, and their boundaries have measure zero. The resulting law on finite rows has exact rational probabilities. If the rectangle has intercept bounds 0 and 1 and the largest of the sites and the endpoint denominators is \(T\ge1\), every cell vertex has a common denominator for its two coordinates of at most \(T\). Intersections of two nonparallel site lines have determinant \(a_i-a_j\); the rectangle boundaries give the other cases. The barycenter of three noncollinear vertices lies in the cell and gives both parameters with common denominator at most \(3T^3\). Consequently a finite averaged inequality also has a rational attaining-or-better parameter pair whenever the criterion is a real-valued function of the rounded row.

The companion program integrates the cell areas in exact rational arithmetic by taking a vertical slice at the midpoint of each slope interval. The length between successive intercept boundaries is affine there. It tests both positive and signed or weighted products. The Lean file proves the discrete sum-reflection argument, including numerator offsets of bounded oscillation, in the pinned toolchain; the Fourier estimates above are mathematical proofs.
