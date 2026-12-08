# R2.H1: direct singular cap support via a neighborhood retract

Paper-level integration lemma only; no new native Lean acceptance. Alternative to reverse-flag-cap-support.md. It avoids a compatible triangulation of the pair (M,D) and the simplicial-to-singular cap comparison. Only individual finite triangulability of the closed support D (or a neighborhood retraction for D by another construction) is used. The actual projective geometry and period comparison remain open.

## 1. Explicit retract for an abstract finite complex

Let K be a nonempty finite abstract simplicial complex on a finite vertex set I. Realize |K| in R^I by nonnegative coordinates summing to 1 with support a face of K. Let N be the finite collection of minimal nonfaces (nonempty subsets not in K, all of whose proper subsets are in K). For x in R^I put

    p_i(x) = max(x_i,0),
    t(x) = max({0} union { min_{i in F} p_i(x) : F in N }),
    u_i(x) = max(p_i(x)-t(x),0),
    S(x) = sum_i u_i(x).

All these functions are continuous, since the extrema are finite (with 0 included in the maximum if N is empty). The support of u is a face: if it contained a minimal nonface F, every p_i for i in F would exceed t, contradicting the defining maximum. On |K| each minimal nonface contains a zero coordinate, so t=0, u=x, S=1. Thus O={x:S(x)>0} is an open neighborhood of |K|, and rho(x)=u(x)/S(x) is a continuous retraction O -> |K|. This also treats a full simplex and isolated vertices; the empty support space is handled separately.

If D is a nonempty closed subset of a metric space M and has a homeomorphism h:D -> |K|, apply the Tietze extension theorem to each bounded real coordinate of h to obtain a continuous H:M -> R^I extending h. Then V_0=H^{-1}(O) is an open neighborhood of D and

    r = h^{-1} o rho o H : V_0 -> D

is a retraction. This does not require a triangulation compatible with M. In the intended use D is a compact projective algebraic subset; individual semialgebraic triangulability is sufficient after the projective projector model has been compared with complex points.

## 2. Homotopy in the ambient manifold, not necessarily in V

Suppose M is compact and embedded as a closed subset of a finite-dimensional real normed vector space E, with a continuous retraction R:W -> M from an open ambient neighborhood W of M. In the smooth-projective case the existing W863ProjectiveRetraction construction is intended to supply R (its relevant closure still requires native checking). Alternatively a separate finite triangulation of M supplies R by the preceding Tietze argument in E.

Compactness gives epsilon>0 such that every point within epsilon of M lies in W. Shrink V_0 to the open subset V={x in V_0 : ||x-r(x)||<epsilon}, which contains D since r fixes D. Regard r(x) as a point of M in E. Then

    L(x,t) = R((1-t)x + t r(x)),  0 <= t <= 1

is a homotopy V x [0,1] -> M from the inclusion V -> M to the composite V -> D -> M. The segment stays in W by its distance from x in M. It fixes D but need not stay in V; that is not required for equality of the induced maps to H_*(M). This avoids any regular-neighborhood or strong-deformation-retraction requirement.

## 3. Singular cap product produces a V-supported cycle

Let U=M minus D and let alpha in H^q(M;Q) restrict to zero on U. Let z be an arbitrary ordinary singular n-cycle, 0<=q<=n. Choose a representative cocycle a of alpha. For q>0 there is a cochain b of degree q-1 on U with delta b=a|U. Extend b by zero on singular generators not entirely in U (a singular cochain is a linear functional on the free rational chain space, so no continuity condition is imposed on b). Then a'=a-delta(extended b) is a cocycle representing alpha and vanishing on every singular q-simplex entirely in U. For q=0, ordinary cohomology has no degree -1 coboundary, so a itself vanishes on U.

The sets U,V form an open cover of M. For each of the finitely many singular simplices in z, pull the cover back to the compact standard simplex and take a Lebesgue number. Iterated barycentric subdivision has mesh tending to zero, hence one common subdivision depth m makes every generator of z'=sd^m(z) entirely contained in U or V. The standard supported subdivision chain homotopy gives [z']=[z]. In the registered development the existing subdivision mesh, naturality and homotopy constructions are a possible implementation of this step; no new native claim is made.

On a singular n-simplex sigma use the ordinary Alexander-Whitney front/back formula

    a' cap sigma = a'(sigma restricted to [0,...,q]) *
                   (sigma restricted to [q,...,n]).

For any generator entirely in U the coefficient is zero. Every remaining generator of z' lies in V, so every surviving tail simplex lies in V too. The standard singular cap boundary identity (or the alternating deletion calculation below) makes c=a' cap z' a cycle in M. Since inclusion of chains from V is injective, c has a unique supported lift to a cycle c_V in V. Thus [c]=alpha cap [z] lies in the image of H_{n-q}(V) -> H_{n-q}(M). By the homotopy in section 2 this equals the image of the pushforward of r_*[c_V] under D -> M, for this class. In particular,

    ker(H^q(M) -> H^q(M minus D)) cap [z]
      subset im(H_{n-q}(D) -> H_{n-q}(M)).

No Poincare duality is used for this inclusion. If D is empty, restriction is the identity and the inclusion holds trivially. If D=M, support is automatic. If M is empty, all ordinary chain groups vanish.

### Chain identity for implementation

For n>q the convention above gives

    boundary(a cap sigma) = (-1)^q (a cap boundary sigma - (delta a) cap sigma).

Indeed, in a cap boundary sigma the terms deleting an index i<=q have the common tail [q+1,...,n] and evaluate on [0,...,q+1] with i omitted. Subtracting (delta a) cap sigma cancels these terms and leaves the term with i=q+1 from the coboundary, with coefficient (-1)^q a([0,...,q]) on that same tail. Terms deleting i>=q+1 have coefficient (-1)^i a([0,...,q]) and tail [q,...,n] with i omitted. These are exactly (-1)^q times the alternating tail boundary. For n=q the output is in degree zero and the ordinary boundary is zero. Applying the identity to a cycle and cocycle gives the claimed cycle property. The analogous identity with a coboundary shows independence of the cohomology representative, and with a boundary shows independence of the homology representative.

## 4. Apply to the divisor realization gap

For the resolved projective component M of complex dimension k+1, the desired rational degree-two class alpha is a scalar multiple of the singular first Chern class of an algebraic line bundle. Its restriction to the analytic locus of a trivializing Zariski open is zero once the Chern comparison is established. Apply section 3 to the fundamental singular cycle in degree 2k+2 and q=2. Ordinary cap-product Poincare duality identifies the resulting class with PD(alpha), represented by a cycle carried on D of dimension <=k, then push forward by the proper algebraic map. The registered ordinary support criterion for its image is a separate obligation treated by the analytic chart incidence route.

Compared with the reverse-flag proof, this route trades compatible pair triangulation and simplicial cap comparison for individual triangulability, Tietze extension, an ambient retraction, and the ordinary singular cap identity. It uses the already investigated registered subdivision and homotopy transport route. No claim of measured dependency or byte savings. The singular cohomology/Chern naturality and period comparison, pure rational polarized lifting, actual geometry and proper-image algebraicity, PD, and native verification are still necessary. No active verification input has been changed.
