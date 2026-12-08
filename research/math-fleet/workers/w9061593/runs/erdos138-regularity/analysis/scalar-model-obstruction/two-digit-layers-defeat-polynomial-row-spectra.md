# Two genuine digit layers defeat polynomially varying physical Bohr dictionaries

For fixed rank, fixed radius and fixed polynomial degree, even polynomially varying physical frequencies need not furnish a Bohr subset of the true four-difference domains of a positive family of separately sixth-Freiman rows. The example nevertheless admits a positive-density power-width physical model by two successive localizations.

Choose N≥2, a prime 128N²<p<256N², and D={a+6Nb: 0≤a,b<N}. Write v(a+6Nb)=b. For x=a+6Nb∈D with b≠0, keep precisely those y∈F_p with by∈D, and put
\[
 S=\{(x,y):x\in D,\ v(x)\ne0,\ v(x)y\in D\},\qquad g(x,y)=v(v(x)y).
\]
There are exactly N(N−1)N² points in S, a positive fraction of F_p² uniformly in N. In a fixed x-row the physical y-domain is b⁻¹D and g is the dilated digit map. In a fixed y-row, x↦y v(x) is sixth-Freiman on its physical subset of D: first apply the original digit law to the six original x marks, then multiply the resulting equality by y. Its values lie in D on that row, so composition with the second digit map remains sixth-Freiman. Every true coordinate row thus has the required law. Each occupied x-row has at most N agreements with any scalar affine output, yielding ambient agreement O(N⁻¹) for every global scalar multiaffine polynomial.

## A quantitative elementary approximate-annihilator lemma

Let K=(k₁,…,k_m) be any list in F_p and B={t: |e_p(k_jt)−1|≤ρ for every j}, with 0<ρ≤1. Suppose Re e_p(bt)≥1/2 on all B. Then
\[
 b=\sum_{j=1}^m n_j k_j,\quad |n_j|\le M(m,\rho)
\]
for some integers n_j. The bound is uniform in the prime, all the frequencies, and all their dependencies. An explicit permissible M is any positive integer with 3(2M+1)^m(1−ρ²/4)^M<1.

Indeed set W(t)=∏_j ((1+Re e_p(k_jt))/2)^M. Each individual factor has nonnegative Fourier coefficients on the harmonics from −M to M, and its central coefficient is C(2M,M)/4^M≥1/(2M+1) because it is the largest of 2M+1 coefficients summing to one. Averaging the full product by character orthogonality therefore gives E W≥(2M+1)^−m; any further zero-frequency collisions have nonnegative weights. On the complement of B at least one factor is ≤(1−ρ²/4)^M, using |z−1|²=2−2Re z on the unit circle. Consequently
\[
 \Re\mathbb E_t W(t)e_p(-bt)\ge \tfrac12(2M+1)^{-m}-\tfrac32(1-\rho^2/4)^M>0.
\]
Its Fourier expansion only contains the bounded integer combinations of k_j in the claim. This is an exact frequency inclusion, rather than a correlation heuristic.

## Nonexistence of bounded-degree dictionaries on these genuine rows

Allow arbitrary scalar polynomials κ₁(X),…,κ_m(X) over F_p of degree ≤r, with coefficients allowed to change with p. Suppose their rowwise simultaneous Bohr neighborhood really lies in 2R_x−2R_x for some occupied x=a+6Nb, where R_x=b⁻¹D. Every z∈2D−2D has an integer representative of absolute value at most (2N−2)(6N+1)<12N². Hence Re e_p(bt)>1/2 throughout 2R_x−2R_x. The lemma forces
\[
 b=\sum_j n_j\kappa_j(a+6Nb)
\]
for some integer vector with |n_j|≤M(m,ρ).

For each fixed vector the right-hand side is one polynomial K(X) of degree ≤r. If it is nonconstant, fixing b gives at most r distinct solutions a, by the field root bound. Thus it agrees at at most rN occupied rows. If it is constant, there is at most one compatible b and at most N choices of a. The union over all vectors proves that at most (2M+1)^m max(1,r)N of the N(N−1) occupied original rows have the Bohr property. The fraction tends to zero. Allowing a different subset of the listed generators on every row cannot improve this bound: the neighborhood for the whole list is contained in the neighborhood for every subset.

The obstruction concerns the full four-difference containment needed by the physical chart argument. It is stronger than a failure to include one prominent Fourier coefficient as a literal dictionary member. It uses the real row selectors and original characteristic-p equations. A realization of these two-layer marks as heavy coefficients of one common balanced Gowers input is a distinct question.

## Local solution within the example

Make a physical power-width partition for the first sparse gate x↦v(x) by its bounded Bohr dictionary. On every first-stage cell with true marks, the full-chart extension is affine in x and agrees with v at all actual x participating in S. Its product with y is therefore a genuine physical multiaffine polynomial on that cell. Apply the physical degree-descent partition to the Bohr characters of the second D evaluated at this actual product polynomial. On the resulting power-width cells the second digit gate extends to one multiaffine polynomial agreeing at every true mark. Both stages are partitions of all contributing physical cells, so no assumption about independence of S from either stage is needed to retain positive marked density. This example requires resolving a sparse Freiman feature before the transverse frequencies become ordinary polynomials.
