# Metric deformation of the projective tripartite grid: generic rigidity and genuine exceptional metrics

2026-12-04; W15, Erdős 104. This is ordinary mathematics, not an accepted Lean proof of the unrestricted problem. It extends the local theorem in grid-generation2-local-rigidity.md without redoing the already established projective closure. It also produces an actual obstruction to trying to make that second-order stress uniformly nonzero.

## 1. General chart, normalized directions, and the unique stress

Let M be an invertible real 3 by 3 matrix taking the affine integer grid to a projective chart. Write (X_e,Y_e,D_e)=M(i,j,1), c_e=(X_e/D_e,Y_e/D_e), on the 19 core cells 0<=i,j<=4, 2<=i+j<=6. Assume D_e is nonzero on all these cells and the fifteen support lines have pairwise nonparallel nonzero normals. Choose their homogeneous equations by applying M^{-T} to the original equations x=i, y=j, x+y=k, with a common scaling if desired. Write N_l for the raw normal, h_l^0 for its offset. Then N_Ai+N_Bj=N_E(i+j), and the same relation holds for h^0. Let J be a quarter-turn and T_l=JN_l. Choose arbitrary signs s_l in {+1,-1}; the initial primal points are v_l=s_l N_l/|N_l|.

The limiting center-split classification extends to every such chart. Indeed, scaled limiting heights satisfy a_i+b_j=d_(i+j). As in the existing argument, the consecutive-difference graph on the core is connected, giving a_i=a+ti, b_j=b+tj, d_k=a+b+tk. This solution space has dimension three. The two translation height vectors N_l dot U and the original offset vector h_l^0 span it: translation has dimension two, and h^0 is not a translation height vector because the grid lines are not all concurrent. Thus every center velocity is W_e=U+sigma c_e. A nontrivial normalized split has sigma != 0. Distinct cell points and nonparallel supports ensure all nine join/meet intersections in the existing eighteen-to-nineteen closure argument remain transverse. The four-point projective frame and seed charts are valid after projective transformation. The reconstruction and O(rho) estimates from grid-generation2-local-rigidity.md therefore apply to every such fixed chart, also with any orientation signs.

Let b_e be the coefficient array of (X-1)^2(Y-1)^2(X-Y)^2, and w_e=D_e b_e. For each support l choose any point c_l on it, and write c_e=c_l+t_el T_l on its incident cells. Both D_e and D_e t_el are affine functions of the varying integer index along the support. The stress moment conditions are sum_e w_e=0 and sum_e w_e t_el=0 on every support. Conversely any stress w for the concurrency linearization, after eliminating each center's two coordinates, has these two moments zero. Writing b=w/D, the two independent affine functions D and D t span all affine functions of the integer index: their independence follows from distinct cell points and D != 0. Thus b has zero sum and first moment on every row, column and diagonal. Extending b by zero at the six omitted cells, its bivariate polynomial is divisible by (X-1)^2(Y-1)^2(X-Y)^2. For the diagonal condition, use F(X,X)=0 and the first X derivative at X=Y, equivalent to double divisibility. Since degrees in X and Y are at most four, b is a constant multiple of the displayed polynomial. Hence the 19 by 30 reduced linearization has precisely one left-kernel dimension and rank 18. The same argument works on all 25 cells with the four additional diagonal labels: those six cells have zero stress.

## 2. Exact metric criterion

Apply any invertible real linear map L to the center arrangement (not to actual unit circles). The new primal base points are s_l L^{-T}N_l / |L^{-T}N_l|. Use G=L^T L, a positive definite symmetric 2 by 2 matrix. Write eta_l=+1 for A,B and -1 for E, and

    kappa_l = sum_{e incident to l} w_e t_el^2.

The value does not depend on the choice of c_l because the first two moments vanish. The necessary second-order system after correcting the auxiliary concurrency arrangement is

    v'_l dot d_e = B_l + K_l (Jv'_l dot Lc_e) + |Lc_e|^2/2.

Here U and the nonzero scale sigma were absorbed into free B_l,K_l and into a common scaling of d_e, as in the existing proof. Multiply by s_l |L^{-T}N_l|, eliminate d_e in each cell by adding A and B and subtracting E, and sum against w. All constant and tangential terms vanish. The remaining forcing is one half of

    F_s(L) = sum_l eta_l s_l |L^{-T}N_l| sum_{e incident to l} w_e |Lc_e|^2
           = |det L|^{-1} sum_l eta_l s_l kappa_l (T_l^T G T_l)^(3/2).

The first equality is the stress test; the second uses the two vanishing moments to replace the inner sum by |LT_l|^2 kappa_l and the planar identity |L^{-T}N|=|L JN|/|det L|. The scalar obstruction is therefore precisely

    H_s(G) = sum_l eta_l s_l kappa_l (T_l^T G T_l)^(3/2).

There is no missing second-order linear constraint: rank 18 and the unique left-kernel vector imply that H_s(G)=0 is *equivalent* to consistency of the reduced inhomogeneous equations. The two independent normal equations per cell then recover d_e; the third holds because N_E=N_A+N_B. One can choose radial second-order point velocities from the free B_l after subtracting half the squared tangential velocity. Thus this equivalence is about second-order jets with the prescribed nonzero center velocities, not actual solutions of the unit-circle equations. If H_s(G) != 0, the existing nonlinear normalized-sequence argument proves genuine local coincidence of all named centers, for the given oriented base tuple. No bound uniform in degenerating metrics or charts is asserted.

## 3. Every fixed nondegenerate chart has a controlled generic metric escape

The A4 row has weights b_(4,0),b_(4,1),b_(4,2)=(1,-2,1). Put D_(4,j)=d+ej and t_(4,j)=(a+bj)/(d+ej). Then its coefficient is exactly

    kappa_A4 = a^2/d - 2(a+b)^2/(d+e) + (a+2b)^2/(d+2e)
             = 2(bd-ae)^2/[d(d+e)(d+2e)] != 0.

The identity is obtained by clearing the three denominators. Distinct points give bd-ae != 0. This holds even if the denominator changes sign; no positivity of D is needed. The adjacent Lean file formalizes this identity and its nonvanishing, pending the pinned helper run.

For any fixed chart, select a unit vector u so that r_l=(u dot T_l)^2/|T_l|^2 are pairwise distinct. Such u exists because the directions T_l are pairwise nonparallel: for a pair of distinct normalized directions, equality of squared dot products is the union of two lines through the origin. There are only finitely many pairs. For G(t)=I+t uu^T with t near zero, write

    H_s(G(t)) = sum_l C_l (1+t r_l)^(3/2),
    C_l=eta_l s_l kappa_l |T_l|^3.

C_A4 != 0. If derivatives of orders 0 through 14 all vanished at zero, division by the nonzero falling factorial (3/2)(1/2)... would give sum_l C_l r_l^k=0 for k=0,...,14. The Vandermonde matrix of fifteen distinct r_l is invertible, contradiction. Hence for each sign pattern the analytic one-parameter function has some nonzero derivative of order at most fourteen. By its Taylor series it is nonzero for all sufficiently small positive t. Since the sign patterns are finite, one common sufficiently small interval works for all orientations. This yields a controlled *order of metric escape* from any fixed admissible chart, even a chart with zero stress at its original Euclidean metric. The size of that interval depends on the chart; it is not a density-to-geometry theorem. The same argument after changing the reference metric proves that the exceptional metrics have empty interior. Equivalently they lie in a proper algebraic locus: multiply the linear combinations of z_l^3 over all independent radical signs and then substitute z_l^2=T_l^T G T_l. The product is even in each z_l; it is a polynomial in entries of G, nonzero by the preceding simultaneous metric escape. No artificial genericity assumption has been added to the original conjecture.

## 4. A genuine exceptional metric exists, even for the original positive orientations

One cannot strengthen the conclusion to nonzero H on every admissible metric. Use the explicit chart D=9+i+2j, c=(i,j)/D and original raw normals N_A=(9+i,2i), N_B=(j,9+2j), N_E=(9+k,9+2k). Use all s_l=+1. Exact rational evaluation of the fifteen eta_l kappa_l gives the following five coefficients for each family (E indices 2 through 6):

    A: 2/3315, -5/2016, 868/230945, -5/2016, 2/3315
    B: 1/858, -3/910, 223/61880, -11/6120, 1/2907
    E: -1/858, 3/910, -223/61880, 11/6120, -1/2907

For rank-one semidefinite metrics xx^T the radicals are integer absolute cubes. The exact evaluations are

    H_+( (1,1)(1,1)^T ) = -9697/4157010 < 0,
    H_+( (1,2)(1,2)^T ) = 18063/646646 > 0.

For actual positive definite metrics take delta=1/10000 and G_-=delta I+(1,1)(1,1)^T, G_+=delta I+(1,2)(1,2)^T. The companion exact standard-library Python certificate bounds the square roots by rational intervals, proving

    -0.002332 < H_+(G_-) < -0.002331,
     0.027933 < H_+(G_+) <  0.027934.

These strict signs are not floating-point assertions; the script checks each rational square-root bracket by integer arithmetic, verifies all stress moments, independently recomputes each kappa using squared center lengths, and computes the exact rank of the 19-row matrix. The segment G(lambda)=(1-lambda)G_-+lambda G_+ stays positive definite. By continuity there is lambda in (0,1) with H_+(G(lambda))=0. Taking the positive-definite square root L gives a nondegenerate metric chart (linear invertibility preserves all distinct line directions and all join/meet transversality). By Section 2 its second-order center-splitting system is consistent. The same holds for all 25 cells, because the unique stress has zero entries on the six extra cells. This is an existence proof for a truly exceptional metric, not a claim that a finite numerical search found one.

## 5. Consequences and next obligations

The metric obstruction is generic but cannot universally rule out abstract grid realizations, even after fixing the projective arrangement and all positive orientations. In particular an argument that applies the previous nonzero radical certificate uniformly across all metric charts is false. A higher-order compatibility calculation at this exceptional locus is a new concrete direction: use the free second-order jets and the existing projective reconstruction, and look for the next independent stress or a genuine analytic splitting family. A zero second-order stress does not itself imply any exact circles off the common-center base. A full Erdős 104 proof would still need an unrestricted extraction or entirely different sparsity argument, not just generic behavior. The official target remains open, no target signature is altered, no checker acceptance is claimed.
