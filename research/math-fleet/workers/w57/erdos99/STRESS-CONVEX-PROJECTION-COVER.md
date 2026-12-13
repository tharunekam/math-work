# Convex projection capacity and shortening criterion for original contact tie sets

Written mathematical continuation of STRESS-PROJECTION-TRANSPORT.md (317ef0ae7daaf672e942cedbd63d88310e99aa79) and STRESS-FRACTIONAL-MATCHING.md (8281e7759ecf8609729922fae5b9acd9c3863a76). No new Lean verification. The root remains open.

## Projection test, stronger than averaging directional cuts

Use E, F, D>1, and the normalized nonnegative equilibrium weights alpha, beta of the transport note. For a pair xy define g_xy(w)=(x-y) dot (w_x-w_y)/|x-y|^2. For every site velocity w, sum_E alpha*g_e(w)=sum_F beta*g_f(w). The statements apply equally to stresses on tied subsets, whenever such a stress exists.

Let K be any nonempty compact convex set in the plane and P_K the nearest-point projection. Its variational characterization is (x-P_K x) dot (z-P_K x)<=0 for all z in K (differentiate squared distance along a segment in K). Apply this twice at x,y, taking z=P_K y,P_K x respectively, and add to obtain
    (x-y) dot (P_K x-P_K y) >= |P_K x-P_K y|^2 >= 0.
Thus w_x=P_K x has g_e(w)>=0 for every pair. If both endpoints are in K then g_e(w)=1. Write width_K(u)=max_{z in K}u dot z - min_{z in K}u dot z, d_K=diam K. For a diameter chord f oriented along unit vector u_f,
    0<=g_f(w)=u_f dot (P_K x-P_K y)/D <= width_K(u_f)/D <= d_K/D.
Testing equilibrium therefore gives the exact upper bound
    sum_{e in E, endpoints in K} alpha_e
      <= (1/D) sum_F beta_f u_f dot (P_K x-P_K y)
      <= (1/D) sum_F beta_f width_K(u_f)
      <= d_K/D.                                                    (1)
It is valid for a singleton or segment as well as a full-dimensional set. No assumption about convex hull shape, angular distribution of chords, or strict positivity of every weight is necessary.

For ANY family H of unit contacts, take K to be the convex hull of its endpoints. The diameter of a finite set equals that of its convex hull: for convex combinations p=sum_i lambda_i p_i, q=sum_j mu_j p_j, |p-q|<=sum_ij lambda_i mu_j |p_i-p_j|. Consequently
    sum_H alpha_e <= diam(endpoints H)/D.                          (2)
If H is empty this is vacuous. Retaining the middle terms of (1) can improve the bound in anisotropic geometry.

## Midpoint localization and disjoint original unit contacts

If K is the radius-(r+1/2) closed disk centered at o, every unit edge whose midpoint lies in the radius-r disk has endpoints in K. Hence
    sum_{|m_e-o|<=r} alpha_e <= (2r+1)/D.
This improves the former 4(2r+1)/(pi D) bound. More generally for midpoint region K, use K+closed_ball(0,1/2), whose diameter is d_K+1. For D>=160 and r=D/4, outer stress mass is at least 1/2-1/D >=79/160, i.e. at least 49.375 percent. By the independently written star-capacity and triangle-free fractional matching rounding proof, the ordinary matching of original unit edges outside the disk has cardinality
    >= (2D/5)(1/2-1/D) = (D-2)/5 >=79D/400.
These are exact unit edges, not the arithmetic nonunit matching. The bound is linear in D.

## Strict shortening from covers, even without an assumed stress

Let E0 be a nonempty family of original unit edges, F0 a nonempty family of original diameter chords. Suppose every edge of E0 has both endpoints in at least one member of a finite family of nonempty compact convex sets K_i. Define
    w_x=sum_i P_{K_i}(x), L=sum_i diam K_i.
For every e in E0, g_e(w)>=1 (one term equals one, the other terms are nonnegative). For every f in F0,
    g_f(w)<= (1/D) sum_i width_{K_i}(u_f) <= L/D.
Thus if max_{f in F0} sum_i width_{K_i}(u_f)<D, in particular if L<D, the normalized first-order pair rates have a strict gap. This criterion allows long thin sets and uses actual chord directions. The special case of a midpoint disk cover has sufficient condition sum_i(2r_i+1)<D. Accordingly every normalized equilibrium stress has sum_i(2r_i+1)>=D for any disk cover of all its positively weighted contact midpoints, improving the former pi D/4 bound.

When E0=E and F0=F, this is an explicit first-order shortening of the same cardinality: take x(t)=x+t w_x. The derivatives of the squared pair ratios at zero are 2g_e(w), and all inactive pairs have strictly positive slack relative to their thresholds. Finiteness implies for sufficiently small positive t that the minimum normalized unit length exceeds the maximum normalized diameter length. Scaling by the new minimum distance yields a competitor with minimum exactly one and diameter strictly smaller than D. This contradicts global optimality.

The same cover works for genuine second-order shortening on the tied families from the prior affine-plus-quadratic deformation. Specifically suppose x(t)=x+t v_x, the minimum g_e(v) among E equals the maximum g_f(v) among F, with tie sets E0,F0. For x(t)=x+t v_x+t^2 M w_x the coefficient of t^2 in each squared normalized pair length is h_xy+2M g_xy(w), where h_xy=|v_x-v_y|^2/|x-y|^2. Let gamma=1-max_{F0} sum_i width_{K_i}(u_f)/D>0. Pick positive M with 2M gamma>max_{F0}h_f-min_{E0}h_e. The second-order coefficients have strict gap on the ties, while first-order-strict comparisons and inactive comparisons persist for sufficiently small t. This again gives a strict same-cardinality diameter reduction after normalization. No first-order stress existence is needed for this direct deformation argument.

## Scope and limitation

A cover of a tie set by connected components' endpoint hulls is one special case: if the sum of those component diameters is less than D, the tie cannot obstruct a second-order descent. Another is a cover by small near-triangle clusters, whenever every tied contact is actually contained in one. Neither cover hypothesis has been shown to follow from the many disjoint nonunit near edges. A ring-like contact skeleton of diameter D may evade the test. The improved mass bound and deformation criterion do not prove the unrestricted exact triangle statement, do not transfer triangles from an auxiliary minimizer, and do not justify a catalog submission.
