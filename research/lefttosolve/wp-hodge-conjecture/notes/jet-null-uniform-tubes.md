# Uniform tube estimate for the projected singular-jet locus

Status: new paper proof, not a Lean kernel result. Worker base 61d92366fbb3cf2be5c7cd29558164b4510fb044. This is an alternative to the minor-parametrization route in augmented-homogeneous-jet-rank.md and the compact-patch integration in compact-jet-patches.md.

## Quantitative finite-net alternative

Fix one compact closed parameter ball K inside a normalized registered chart domain. Identify the coefficient space C^(n+1) with real Euclidean space of dimension N=2(n+1); the chart has real dimension m=2d. Let A(t): C^(n+1) -> C^(d+1) be the complex-linear value-and-first-derivative test
A(t)c = (sum_j c_j q_j(t), (sum_j c_j D_l q_j(t))_l).
The previous augmented jet injectivity gives surjectivity of A(t), by ordinary matrix transpose rank (not Hermitian conjugation). We use the Hermitian adjoint only for estimates. In particular d <= n. The holomorphic derivative regularity supplies real C^1 matrix entries on the normalized open domain, so A is Lipschitz on K by the bounded derivative estimate along line segments in the convex ball. Write L for a Lipschitz bound.

On K x the unit sphere of C^(d+1), the continuous function (t,y) -> ||A(t)^* y|| is strictly positive, since surjectivity implies injectivity of the adjoint. Compactness gives a single lower bound sigma > 0. The case K empty is trivial; the target sphere is nonempty since d+1 >= 1. For each t, the orthogonal complement V_t of ker A(t) equals range A(t)^*. For v=A(t)^* y in V_t, Cauchy-Schwarz gives
  ||v||^2 = <A(t)v,y> <= ||A(t)v|| ||y|| <= ||A(t)v|| ||v||/sigma.
Thus ||A(t)v|| >= sigma ||v|| (including v=0), and orthogonal decomposition gives
  dist(c,ker A(t)) <= ||A(t)c|| / sigma.
This avoids selection of a coefficient minor, inverse-block differentiability, and parametrization of the incidence set.

Fix R>0 and let B_R = {c : ||c||<=R}. For 0<epsilon<=1, cover K by at most C_K epsilon^(-m) balls of radius epsilon centered at t_i in K. For example use a regular grid of cubes of side epsilon/sqrt(m), choose a representative point of K in each occupied cube; when m=0 use the single point. The constant depends only on the bounded chart ball and m. If c in B_R is singular at t in K, choose i with ||t-t_i||<=epsilon. Then
  ||A(t_i)c|| = ||(A(t_i)-A(t))c|| <= L R epsilon.
Consequently c lies within distance rho=(1+LR/sigma)epsilon of ker A(t_i). The positive extra 1 avoids a degenerate radius if L=0.

The real codimension of every ker A(t_i) is r=2(d+1), with real kernel dimension k=N-r. Choose a real orthogonal coordinate decomposition into kernel and its orthogonal complement. The Euclidean volume of
  {c in B_R : dist(c,ker A(t_i)) <= rho}
is at most v_k R^k v_r rho^r, where v_j is unit ball volume in real dimension j (v_0=1). Indeed this tube is contained in the orthogonal product of the kernel ball of radius R and the complementary ball of radius rho. The bound is independent of i. Hence the outer measure of the bounded bad coefficient locus is at most
  C_K v_k R^k v_r (1+LR/sigma)^r epsilon^(r-m)
  = C_R epsilon^2.
Let epsilon tend to zero. Countably many integer R exhaust coefficient space, so the entire projected bad locus is Lebesgue-null. It is also closed by the previous compact tube argument. The result works in d=0 and d=n without exceptional rank assumptions. For finitely many compact normalized chart patches, take their finite union of bad loci. The complement is open dense, and intersects the earlier open detector-avoidance slice with all tail rows fixed. The same argument supplies a quadratic tube-cover upper estimate for the bounded bad coefficient locus, not a lower bound or an effective numerical modulus for the registered variety.

## Formalization obligations and scope

This substitutes three standard metric/measure adapters (finite Euclidean net with cardinal bound, uniform adjoint lower bound plus orthogonal decomposition, and volume bound for a product tube) for minor selection, differentiability of inverse blocks, and the lower-dimensional image theorem. It does not dispense with actual registered chart regularity, complex rank, finite compact cover, or conversion from the coordinate Lebesgue measure to the coefficient space measure used in Lean. All these steps remain to be assembled and checked. In particular, do not mark any named declaration or R2.H1/H2 as accepted on the basis of this note. It is independent of the Stokes and H2 repair paths. No changes to root W863*.lean, stock checker inputs, manifests or workflows.

Source dependencies as read at base: W863HomogeneousJetRank 341ed90741251c27251c61b390038c6b92ea3aff; W863CompactJetPatches c33b5b775baf21807e1992d1eee0b737715e8811; existing normalized chart and holomorphic derivative modules. Previous W863LowerDimensionalImage uses zero-padding instead, and may remain the easier formal route if its adapters are available.
