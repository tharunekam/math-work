# Pointed crossing-diameter cones and a projection-free coordinated acceleration bound

2026-12-11 UTC; w57 generation 3; run w57-erdos99-20261205. Written conditional mathematics, not yet independently reviewed or Lean-formalized. Inputs: NEUTRAL-FREE-DIRECTIONAL-GRAPH.md, NORMAL-CONE-TRACK-SPINE.md, NARROW-QUOTIENT-SHARP.md and the earlier full-cardinality minimal P-core/component-slack reduction. The new result replaces the individual positive longitudinal projection assumption of the coordinated pure-cut deformation by a collective stress estimate from actual convex-hull normal order. It improves the abstract distinct-direction k >= 2+floor(b/2) budget to k >= r-O(sqrt(r)) for a suitable narrow nested family. It does not close the root.

## 1. Uniform pointedness of the actual crossing diameter cone

Let H be the minimum original-coordinate full-cardinality P-core of an original global optimizer A, D>1, as in NEUTRAL-FREE-DIRECTIONAL-GRAPH.md. Consider one exterior-to-exterior pure contact track cut, with unoriented unit axis u and v=Ju. By strict directional reachability the cut has diameter arcs entering and leaving at the perpendicular event; by NORMAL-CONE-TRACK-SPINE.md its disk crosscut separates the two canonical support-normal transitions t_- and t_+ of -u and +u. Orient all crossing diameter displacements from the side containing t_- to the side containing t_+. The proof below also works if all these vectors are reversed.

Write angles relative to u. A nonneutral crossing vector w with positive v-projection has angle alpha in (0,pi); its outward normal at its target is w/D, in the positive-v semicircle. A crossing vector w' with negative v-projection has angle -beta, beta in (0,pi); its outward normal at its SOURCE is -w'/D, of angle pi-beta in the positive-v semicircle. The boundary arc between the transition points encounters the two sides in order, so the target normal of w is closer to +u in that semicircle than the source normal of w'. This inequality is strict because the two terminals belong to different sides, their open normal cones are disjoint, and their outward diameter normals are strictly inside those cones. Thus alpha+beta<pi for EVERY such pair. If a perpendicular (neutral) diameter crosses, its endpoints are the unique supporting vertices at -u,+u, so its oriented vector is +D u. The entering/leaving strict arcs guarantee both signs are present (with our common orientation, the two signs correspond to opposite arc directions). Hence all crossing diameter vectors lie in the angular interval [-beta_max,alpha_max] of width omega<pi.

Recall that any two distinct oriented diameter vectors of a one-separated configuration of diameter D have separation >=1. For completeness, if w_i=b_i-a_i and m_i=(a_i+b_i)/2, summing the two crossed squared distances yields |m_1-m_2|<=|w_1-w_2|/2. Thus both |a_1-a_2| and |b_1-b_2| are <=|w_1-w_2|, proving the bound if the ordered pairs are distinct. Equal vectors cannot come from distinct ordered pairs. Apply this to the extreme vectors w_+ and -w_-: their ordered pairs are distinct since omega<pi and the two vectors have opposite nonzero transverse signs. Then

    2D cos(omega/2)=|w_+ + w_-| >= 1.

Let m be the unit vector at the midpoint of the angular interval. Every crossing diameter vector w satisfies m dot w >= 1/2. In particular for any nonnegative weights lambda_e, their vector sum satisfies

    |sum_e lambda_e w_e| >= (1/2) sum_e lambda_e.            (P)

If the cut orientation is reversed, negate m and all w; (P) is unchanged. This proof uses each cut's OWN perpendicular event, not a common reference event. It allows negative individual longitudinal projections and arbitrary terminal degrees. It is not a bound on an individual projection onto the unit contact direction.

## 2. Coordinated tangent velocities and the strict acceleration alternative

Take r nested, pairwise edge-disjoint pure exterior cuts, with ordered bands 0,...,r. All crossing unit contacts across cut j, oriented from the lower band to the higher, have vector u_j. Assume these ORIENTED unit directions lie in an interval of width <pi/2; fix a unit tangent v so |v_j-v|<=eta for v_j=J u_j. Each crossing diameter e is oriented from its lower band to its higher band, with vector w_e of length D, and crosses a consecutive interval I_e of cuts. Let E count the actual unordered diameter pairs between bands (not distinct quotient arcs). Set

    L_e(a) = w_e dot sum_(j in I_e) a_j v_j.

Choose 0<beta<=1. Call a chord axial if |w_e dot v|< beta D, and let h be the number of these chords between bands. Impose one linear equation sum_(j in I_e) a_j=0 for each axial chord. Suppose

    eta^2 r / beta^2 < 1/2.                                 (Q)

Claim: On the subspace of those h incidence equations, the inequalities L_e(a)<=0 for every e force a=0.

Proof. Suppose a nonzero a obeys them. Contract all cuts for which a_j=0. This coarsens the bands, leaves the other cuts pure, and does not change any remaining vector or first variation. Let J0 be the nonempty set of retained cuts. A diameter between new bands crosses at least one retained cut. A diameter originally between bands that is now internal is untouched. For each retained cut use the relative translation step t a_j v_j + t^2 b_j, where the vectors b_j in R^2 may be chosen independently. The band displacements are the cumulative sums. Every crossing unit contact has zero first variation and second-order coefficient a_j^2+2 u_j dot b_j. A crossing diameter with negative L_e already strictly shortens for small positive t. For a neutral crossing diameter (L_e=0), write Delta_e=sum_(j in I_e intersect J0) a_j v_j; its second-order coefficient is |Delta_e|^2+2 w_e dot sum_(j in I_e intersect J0) b_j. Require all these contact coefficients strictly positive and all neutral diameter coefficients strictly negative.

If this finite affine strict linear system for b is infeasible, separation of the affine image from the open positive orthant yields nonnegative weights mu_j on the retained unit rows and lambda_e on the neutral crossing diameter rows, not all zero, with

    mu_j u_j = sum_(e neutral crossing j) lambda_e w_e
    sum_j mu_j a_j^2 <= sum_e lambda_e |Delta_e|^2.           (S)

The first identity is the vanishing of the coefficient of each independent b_j; factors 2 cancel. This is the strict Farkas alternative, not an assumption of a stress with every weight positive. Since |u_j|=1, (P) gives mu_j >= (1/2) sum_(e crossing j) lambda_e. Some lambda_e is positive, as otherwise all mu_j vanish. Each such e crosses at least one retained cut whose a_j is nonzero.

For a neutral nonaxial chord Delta_e is perpendicular to w_e. Consequently |Delta_e dot Jv|=|Delta_e| |w_e dot v|/D >= beta |Delta_e|. But v dot Jv=0, so |Delta_e dot Jv|<=eta sum_(j in I_e) |a_j|. For an axial chord, its imposed incidence equation gives Delta_e=sum a_j(v_j-v), with norm <=eta sum |a_j|, which implies the same bound eta/beta times the sum. Thus in BOTH cases Cauchy-Schwarz gives

    |Delta_e|^2 <= (eta^2 r / beta^2) sum_(j in I_e) a_j^2.

Combine this with (P) and (Q):

    sum_e lambda_e |Delta_e|^2
       <= (eta^2 r / beta^2) sum_e lambda_e sum_(j in I_e) a_j^2
       < (1/2) sum_e lambda_e sum_(j in I_e) a_j^2
       <= sum_j mu_j a_j^2.

The middle inequality is strict by the positive crossing weight noted above. This contradicts (S). Therefore the b_j exist.

For sufficiently small t>0 all crossing unit contacts strictly lengthen, all crossing diameters strictly shorten, and all initially inactive inequalities remain strict, by finiteness. All internal distances within the coarsened bands are unchanged. Apply these translations inside arbitrarily close P-realizations fixing H pointwise, reducing t to preserve strict slack of pairs involving outside labels. If every diameter shortens this directly contradicts original global optimality at full cardinality. Otherwise the old component-reduction argument gives a proper original-coordinate P-subcore in a single coarsened band, after undoing its common translation. Both conclusions contradict the choice of H. This proves the claim.

## 3. Quantitative dimension budget, no individual projection hypothesis

The axial incidence subspace has dimension d>=r-h. If d>0, the claim says that the restricted first-order diameter rows positively span its dual. At least d+1 rows are necessary: if there are fewer than d rows there is a nonzero kernel vector; if exactly d and full rank, solve for all row values -1, and if rank deficient use the kernel. Thus k_cross >= r-h+1 when r>h. Here k_cross counts all original diameter pairs between the selected bands; k_D>=k_cross. One may use the rank of the incidence equations instead of h. Repeated chord vectors or repeated quotient arcs are not silently counted as independent equations.

By diameter vector separation, the number of original axial chords is at most floor(2D arcsin(beta))+1, since orienting each axial displacement into the angular interval of width 2 arcsin(beta) around Jv yields a separated set on the radius-D circle. This holds including both signs of w_e in the path order. For eta<=10/D choose beta=20 sqrt(r)/D provided D>=20 sqrt(r). Then eta^2 r/beta^2<=1/4 and h<=20 pi sqrt(r)+1 using arcsin(beta)<=pi beta/2. It follows (also trivially when r<=h) that

    k_cross >= r-20 pi sqrt(r).

In particular for a linear-size actual nested consistently oriented narrow family r=Theta(D), the error is O(sqrt(D)), not O(D^(2/3)); for sufficiently large D the beta hypothesis holds. The earlier sharp abstract reachability construction has about r/2 arcs, and if it were realized by just that many actual original crossing diameter pairs it would violate this new bound for sufficiently large r. Extra actual chord multiplicities, a family with different angular width, or missing track extraction are not excluded. In contrast with the earlier joint-cut lemma, no inequality w_e dot u_j>0 or lower bound on individual longitudinal projections is needed. The same proof with eta=0 and arbitrarily small beta, or no axial equations and only nonaxial chords, recovers a projection-free tangent test for exact-parallel cuts, but the older 2r exact-parallel geometric budget is stronger. No root or full geometric Lean proof claimed.

## 4. Remaining task

Use the new actual crossing-chord multiplicity lower bound together with disjoint track families, the normal-cone ordering and global packing constraints. A single linear-size family is still compatible with k_D=O(D), so this is not a contradiction by itself. No transfer from the original disjoint nonunit matching to a sufficiently large forbidden family, and no solution of the off-core matching alternative, is claimed. All translations act on original-coordinate core sites, with full cardinality restored through P-realizations; no smaller-cardinality global optimum is assumed. This is a written conditional deformation theorem requiring independent review and formal assembly.
