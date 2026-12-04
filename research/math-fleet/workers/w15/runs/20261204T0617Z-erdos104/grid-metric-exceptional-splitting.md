# Actual unit-circle splitting in an exceptional projective-grid metric

**Ordinary mathematical theorem.** There are configurations of 19 strictly convex planar points with 25 distinct unit circles, each containing exactly the three specified labels A_i, B_j, E_(i+j), for 0<=i,j<=4. They can be chosen arbitrarily close to a configuration of 19 distinct points on a single unit circle, with all 25 centers tending to that circle's center. In fact there is at least one fixed admissible metric in the chart family below at which local coincidence fails. This is a genuine exact-contact construction by the implicit function theorem and a sign change, not just a finite second-order jet or numerical example. It disproves a uniform prohibition of this abstract 5-by-5 stencil. It does not supply an asymptotically quadratic family or resolve Erdős 104.

## A. Parameterized base and exact normalized incidence equations

Use the chart from grid-metric-exceptional-locus.md:

    D_ij=9+i+2j, c^0_ij=(i,j)/D_ij,
    N_Ai=(9+i,2i), N_Bj=(j,9+2j), N_Ek=(9+k,9+2k).

The offsets are i,j,k respectively. Include all nine E labels E0,...,E8 here. These 19 normals are pairwise nonparallel, and each of the 25 grid centers is distinct. Their line arrangement is incident exactly in the displayed grid: a center c^0_ij lies on A_i,B_j,E_(i+j) and on no other named support.

Take G_-=10^(-4)I+(1,1)(1,1)^T and G_+=10^(-4)I+(1,2)(1,2)^T. Put G(lambda)=(1-lambda)G_-+lambda G_+, 0<=lambda<=1. All are positive definite. Let L(lambda) be the positive-definite square root, a smooth invertible map on an open parameter neighborhood of this compact segment. For example the 2-by-2 formula is (G+sqrt(det G) I)/sqrt(trace G+2 sqrt(det G)). Denote transformed centers c_e(lambda)=L c^0_e, raw normals M_l(lambda)=L^{-T}N_l, unit normals v_l=M_l/|M_l|, offsets h_l^0=original_offset/|M_l|. Thus M_A+M_B=M_E in each cell, and v_l dot c_e=h_l^0 on its incidences. All separation and transversality constants have positive lower bounds on the compact lambda segment.

Introduce a small real scalar rho. For each label use a local angle theta_l relative to v_l(lambda), and real height h_l. Put

    n_l = cos(theta_l) v_l + sin(theta_l) Jv_l,
    r_l = rho h_l + sqrt(1+rho^2 h_l^2) > 0,
    p_l = r_l n_l.

A center has physical coordinates C_e=rho z_e. Define the normalized residual

    R_el(rho,lambda,theta,h,z)
      = n_l dot z_e - h_l - rho |z_e|^2/(2 r_l).

For rho != 0, R_el=0 is exactly |p_l-C_e|^2=1: r_l^2-1=2 rho r_l h_l, so the squared-distance residual is -2 rho r_l R_el. At rho=0 the base theta_l=0, h_l=h_l^0(lambda), z_e=c_e(lambda) gives all designated incidences, including the omitted cell. These normalized equations are smooth even at rho=0.

## B. Solve eighteen of the core triples exactly, leaving one scalar residual

Keep the six projective seeds A0,A1,A2,A3,B0,B1 fixed in the normalized line coordinates (theta=0 and h=h^0(lambda)); these still yield smoothly varying physical points by the formula above.

Use the nine-step join/meet table from grid-generation2-local-rigidity.md, in its exact order:

| New point label | First cell (two already known contacts) | Second cell |
|---|---|---|
| E2 | (1,1) | (2,0) |
| E3 | (2,1) | (3,0) |
| B2 | (0,2) | (1,2) |
| E4 | (2,2) | (3,1) |
| B3 | (0,3) | (1,3) |
| E5 | (2,3) | (3,2) |
| A4 | (4,0) | (4,1) |
| B4 | (0,4) | (1,4) |
| E6 | (2,4) | (3,3) |

At each step, first solve R_ea=R_eb=0 in z_e for each of its two cells with known labels a,b. At rho=0 the derivative matrix in z_e has rows v_a,v_b and is invertible. The implicit function theorem gives smooth z_e near the base center. Next solve R_el=R_fl=0 for (theta_l,h_l), the new label shared by the two cells. At rho=0 the Jacobian rows are ((Jv_l) dot c_e,-1) and ((Jv_l) dot c_f,-1). Their determinant is nonzero: c_e,c_f are distinct points on the same support with tangent Jv_l. Hence the implicit function theorem gives the new point smoothly and both triples hold exactly. The table uses eighteen distinct core cells. It never changes earlier chosen labels or solved centers.

Finally solve the two known-label equations for A4,B2 in the omitted cell e*=(4,2). Leave its E6 equation unsolved and denote that scalar residual by g(rho,lambda).

All these operations are defined for rho in a common open interval about zero and lambda on the entire compact segment. More explicitly, at each finite step the parameterized implicit function theorem gives a local solution around each (0,lambda_0), with uniqueness in a neighborhood of the prescribed base solution. Finitely many such neighborhoods cover the segment. On overlaps, the solutions agree for sufficiently small rho by local uniqueness along rho=0; a finite subcover of the compact overlaps and shrinking rho yields a single smooth solution. This is the standard implicit function theorem along a compact regular solution graph. The next step uses those smoothly defined parameters. No estimates on unknown angular drift are needed. All nineteen normalized centers and fifteen core points remain uniformly close to their respective prescribed base values.

In particular g(0,lambda)=0 for all lambda, and the construction is valid for actual unit circles whenever rho is nonzero.

## C. The derivative of the omitted residual has the two strict signs

Write omega_e=D_e b_e, where b_e is the nineteen-cell array of (X-1)^2(Y-1)^2(X-Y)^2. It has zero sum and zero first tangent moment on every support, also after L(lambda). Use eta_l=+1 for A,B and -1 for E. All orientations are positive. At rho=0 differentiate each normalized residual at fixed lambda:

    |M_l| partial_rho R_el
      = M_l dot z'_e + |M_l| theta'_l (Jv_l dot c_e)
        - |M_l| h'_l - |M_l| |c_e|^2/2.

The derivative of r_l in the final term does not enter because it is multiplied by rho and r_l(0)=1. Summing over the three labels of a cell with eta signs kills z'_e; summing over cells with omega kills the angle and height derivatives by the two stress moments. Thus

    sum_e omega_e sum_(l in e) eta_l |M_l| partial_rho R_el
        = - H_+(G(lambda))/(2 |det L(lambda)|).

Here H_+ is exactly the metric stress function already derived and certified in grid-metric-exceptional-locus.md, without any choice of the free velocities. By construction all R vanish identically except the E6 residual at e*. Since eta_E6=-1 and omega_e*=D_(4,2)b_(4,2)=17, the identity reduces to

    partial_rho g(0,lambda)
        = H_+(G(lambda))/(34 |M_E6(lambda)| |det L(lambda)|).

The denominator is strictly positive. The exact rational interval certificate check-grid-metric-exception.py proves H_+(G_-)<0 and H_+(G_+)>0. Therefore for every sufficiently small positive rho,

    g(rho,0)<0<g(rho,1).

This follows directly from g(0,lambda)=0 and its strict endpoint derivatives; no nonvanishing derivative at the eventual root is assumed. Continuity in lambda now gives at least one lambda(rho) in (0,1) for which g(rho,lambda(rho))=0. At that parameter all nineteen core triples lie on actual unit circles.

## D. Complete the six boundary cells and obtain distinct exact-three circles

The six omitted-from-core cells are (0,0),(0,1),(1,0),(3,4),(4,3),(4,4). For each, solve the two already known A/B contact equations for z_e as before. Add E1 and E7 by solving their two contact equations in (theta,h), using the same invertible Jacobian on two distinct cells. Add E0 and E8 using their one contact equation: fix theta=0, solve for h, whose derivative at rho=0 is -1. These operations are uniformly defined on the compact segment for small rho, with no extra residual constraint. At lambda(rho) every one of the 25 triples holds exactly.

For small positive rho the actual centers rho z_e are pairwise distinct: the 25 z_e are uniformly close to the distinct c_e(lambda) on the compact parameter segment. The 19 physical points are pairwise distinct and strictly convex, since the reference v_l(lambda) are distinct unit-circle points with a uniform positive exposure margin v_l dot (v_l-v_m)>0 for l!=m. For any nonincident label and cell, R_el at rho=0 equals v_l dot c_e-h_l^0 !=0 because the projective grid has exactly the three displayed supports through each cell. These finitely many nonzero quantities are uniformly bounded away from zero on the compact segment. Hence no extra named point lies on any constructed circle when rho is sufficiently small. This proves exact richness three, not merely at least three.

Choose a sequence of positive rho tending to zero and associated lambda(rho). By compactness some subsequence tends to lambda_*. Its reference primal tuple consists of 19 distinct points on the unit circle, and the actual tuples approach it with all 25 centers distinct. Therefore there is an actual fixed nondegenerate chart metric G(lambda_*) at which local coincidence fails. Also H_+(G(lambda_*))=0, since g(rho,lambda)/rho converges uniformly to partial_rho g(0,lambda) on the compact segment by smoothness. The generic nonzero-stress local theorem is consistent with this exceptional splitting sequence.

## E. Scope and research implication

This proves that the explicit local rigidity from the original Euclidean chart cannot be replaced by an abstract forbidden-grid theorem, even in strictly convex configurations arbitrarily close to one circle, even with exact-three circles and all 25 different centers. It is a substantially stronger counterexample than the first-order grid or the zero second-order stress alone. The mechanism works because the 5-by-5 stencil has one core dependency and the scalar residual can be made to change sign by varying a genuine metric parameter. For larger grids the stress dimension is (m-4)^2 for an m-by-m full grid (when m>=5); simultaneous residuals require more than a single intermediate-value argument. Whether larger patterns can split or enforce a genuinely universal sparsity obstruction remains open. The count here is fixed (25 circles on 19 points) and cannot be inflated to quadratic order by disjoint copies. Do not substitute this finite construction for the exact original target.

The exact arithmetic signs and rank are independently reproducible from the public script and receipt. This IFT proof is ordinary mathematics, not a formally verified geometric theorem; the only new Lean subtask in this run is the three-cell metric coefficient identity, under the existing pinned research-helper CI. The unrestricted H3/root remains unresolved.
