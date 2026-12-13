# Covariance visibility for row-bounded nonnegative spectral approximations

## The general lemma

Let N tend to infinity. Let M be symmetric, entrywise nonnegative, with row sums bounded by a fixed constant. Suppose
    M = sigma ee^T + V D_N V^T + T,
where e is the uniform unit vector, V has t orthonormal columns for fixed t, V^T e tends to zero, D_N is real diagonal tending to an invertible diagonal D, and ||T||op tends to zero. (Modes with zero limiting eigenvalue can be put into T.) Define z_i = sqrt(N) V(i,:), and take a weak subsequential limit zeta of the uniform empirical law of z_i. Then zeta has mean zero and covariance B satisfying
    B^2 = B,    DB = BD.
Thus after orthogonal rotations within the equal limiting eigenvalue spaces, every direction either retains its full second moment or has zero limiting second moment. No partial loss in a single such rotated direction is possible.

Proof. The empirical second moment matrix is I. Tightness and uniform integrability of the first moments yield a mean-zero limit and 0 <= B <= I. For every bounded continuous real f, put f_i=f(z_i) and m_f=integral z f(z) dzeta(z). The empirical means of f and of z f converge to the corresponding integrals by boundedness and uniform integrability of first moments. In normalized Euclidean norm,
    M f = sigma E_n[f] 1 + Z D m_f + o_{L2}(1),
since Z^T Z/N=I, D_N -> D and ||T||op -> 0. The left side is uniformly bounded entrywise by the row bound times ||f||infty. Therefore the empirical scalar linear form z_i^T D m_f is L2-close to a uniformly bounded vector. For any fixed cutoff above twice that bound, its squared mass above the cutoff tends to zero (on those indices its absolute value is at most twice its difference from the bounded vector). Weak convergence and bounded continuous truncations now give
    m_f^T D B D m_f = ||D m_f||^2.
Since I-B is PSD, this implies (I-B) D m_f=0.

The span of m_f for bounded continuous f equals range B: its orthogonal complement consists precisely of u with u dot z=0 almost surely. To see the nontrivial implication, take f(z)=clip(u dot z,-1,1); the product (u dot z) f(z) is nonnegative and zero only when u dot z=0. It follows that
    (I-B) D B=0.
Transposing, B D (I-B)=0. Hence DB=BDB=BD. Using invertibility of D gives B^2=B. This completes the proof.

The assumption of a fixed rank matters; no rate for a growing number of modes is asserted. A localized mode is possible, for example a bounded-size separate block in a row-bounded nonnegative matrix, even when all the other visible modes have full second moments.

## Application to the preceding graph theorem

Use the setting and estimates in pronic_quantized_rectangle.md. In the graph notation M=Q/d, the principal term has coefficient sigma and e can replace the Perron vector with operator error tending to zero. The remaining nonzero limiting exceptional ratios x_j=(d-mu_j^2)/d supply D. The four distinguished roots contribute an operator error O(d^(-1/2)); exceptional ratios tending to zero also go in the error. For irregular graphs this uses the previously proved bounded-r degree/Perron control at the nearest bands; for regular graphs at a fixed offset it is exact up to the distinguished-mode and coefficient errors.

The limit law of X from the rectangle theorem is the pushforward of zeta by D (with zero coordinates added for zero limiting ratios). Indeed g_j/sqrt(N) -> x_j and second moments of z_i are uniformly bounded, so the finite scaling error tends to zero in mean square. Its covariance is D B D. Since B is a projection commuting with D, rotate in each equal-D space to split into fully visible and invisible directions. Visible directions have covariance x_j^2; invisible directions have covariance zero. In particular
    |x_j| <= sqrt(beta) on visible directions,
    number of visible directions >= ceil(L/beta),
using the preceding nonnegative-kernel covariance cap and diagonal lower bound (when beta>0).

Invisible directions cannot have limiting ratio x<-1 at the nearest bands. In fact let v be a rotated unit vector in such a direction. Then v^T M v -> x, while |v|^T e = E_n |z dot u| -> 0 by weak convergence and first-moment uniform integrability. Nonnegativity gives |v|^T M |v| >= -v^T M v. The earlier bound on nonprincipal normalized Q eigenvalues is <=1, and the principal contribution is bounded with projection onto |v| tending to zero. Hence -x <=1. The same argument applies to regular graphs at any fixed offset using the same nonprincipal upper bound. Zero-limit directions already satisfy the bound. Thus every exceptional ratio lies in
    [-max(1,sqrt(beta)), 1].
For shift three at the nearest bands, beta=1/4: every exceptional ratio lies in [-1,1], and every visible direction lies in [-1/2,1/2].

For shift two at residue zero mod 4, beta=5/4 and L=15/4. If r=4 and only three directions were visible, all three would have squared ratio 5/4. Since the positive upper bound is 1, all three ratios would equal -sqrt(5/4). The fourth ratio is at most 1. This contradicts the previously established sum of exceptional ratios >= -3/2, since 1-3sqrt(5/4)<-3/2. Hence every direction in any surviving r=4 sequence is visible.

## Equality classification at shift three

In the preceding theorem shift three gives r>=L/beta, an integer. Suppose equality holds along a sequence at one fixed residue. The trace lower bound L and the covariance upper bound beta I force Sigma=beta I on the entire r-dimensional space. The visibility lemma gives x_j^2=beta for every j. Therefore each exceptional adjacency eigenvalue has squared magnitude divided by d tending (on a convergent subsequence) to 1/2 or 3/2.

There is also an exact geometric classification of the limiting coordinate law nu. Write K(x,y)=beta+x dot y>=0 on the support. Its row integral equals beta, and
    integral integral K(x,y)||x-y||^2 dnu(x)dnu(y)
        = 2 beta tr(Sigma)-2 tr(Sigma^2)=0.
The integrals of the nonnegative norm terms are finite by the row-sum property, and the cross term is integrable by Cauchy-Schwarz. By continuity and positivity of the measure of open support neighborhoods, K(x,y)||x-y||^2=0 for all support pairs. Thus any distinct support points have inner product -beta. Also all support points have squared norm >=L=r beta and the mean squared norm equals L, so every support point has squared norm r beta. Any m distinct support points have Gram matrix beta[(r+1)I_m-J_m], whose quadratic form on the all-ones vector requires m<=r+1. The rank r covariance and zero mean require at least r+1 points. Taking inner products of the zero-mean identity with each support point forces every point to have weight 1/(r+1).

Consequently the equality case has precisely a uniform centered regular simplex with r+1 vertices. At the two strongest progressions the required laws have 28 and 32 points, respectively. These laws are necessary conditions, not constructions of Ramsey witnesses. The abstract simplex laws satisfy the kernel condition, so equality is not excluded by this argument alone.

## Scope

This is a graph-family restriction and a general finite-macroscopic-rank matrix lemma. It relies on the preceding mathematical centering, rectangle and diagonal-residue proofs. The accompanying auxiliary Lean statements address the finite algebraic steps; they do not formalize the full weak-convergence or Ramsey theorem. No unrestricted forbidden order is claimed.
