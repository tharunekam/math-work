# Original core: joint affine-midpoint moments and nonlocal second-order shortening

2026-12-13, w57 support, generation 5 observed. Written mathematics, no new Lean acceptance or independent review. Uses the original-component isolation in STRICT-CORE-AFFINE-ISOLATION.md (4efe99486a44bac8e33e93eda69131ef60222800), and the original internal diameter chord count (W57.ChordCount.exists_connected_core_with_many_diameters). No change to the root claim.

Let A be a triangle-free global optimizer, diameter D>=160, and C its original unit-contact component carrying k>=D distinct unordered diameter pairs. Its cardinality is at least 1242: for 2<=n<=1241 take n sites of a 36-by-36 unit square grid including an adjacent pair, of diameter at most 35 sqrt(2)<160; n<=1 is impossible at this diameter. Thus the inherited strict core affine margin applies. E,F denote the original unit and internal diameter pairs of C. Identify the plane with the complex numbers. For a pair e=(p,q), put d_e=p-q, u_e=d_e/|d_e|, m_e=(p+q)/2 and P_e=conj(d_e)/d_e (the conjugate of the projective moment in the prior note). All features are independent of pair orientation.

## 1. Separated diameter directions and quantitative midpoint hull

For two distinct diameter pairs write their endpoints as m +/- D u/2 and m' +/- D v/2, choosing signs so that their unoriented angle theta is in [0,pi/2]. Set x=m-m'. Both distances |x +/- D(u+v)/2| are at most D. Averaging their squares gives |x|^2 <= D^2 sin(theta/2)^2. If the pairs have no endpoint in common, both same-side distances |x +/- D(u-v)/2| are at least 1. Averaging these squares gives 1 <= 2D^2 sin(theta/2)^2. If the pairs share an endpoint, the distance between their two other endpoints is D|u-v| >=1 (if the shared endpoint is on opposite signs, instead use D|u+v|; that is >=sqrt(2)D, but then it would exceed D, impossible). In either case theta >= 2 asin(1/(2D)) >= 1/D. Thus the k directions are distinct with circular spacing >=1/D on the unoriented circle of length pi.

For a unit projection direction a, the directions with |a dot u| <= s occupy a single closed arc of length 2 asin(s) on that circle, for 0<=s<1. It contains at most 1+2D asin(s) of the k directions. In particular, at least one diameter chord has |a dot d| > 0.47 D: otherwise k <= 1+2D asin(0.47) < D, since sin(0.49)>=0.49-0.49^3/6>0.47, and 1+0.98D < D for D>=160.

Because C is connected and contains a diameter, every site has an incident original unit pair in C. At the lower-projection endpoint of a diameter f, such a unit midpoint has a dot m_e <= a dot m_f - |a dot d_f|/2 + 1/2. At its upper endpoint some unit midpoint satisfies the reverse bound. Consequently
    max_F a dot m_f - min_E a dot m_e > (0.47 D - 1)/2.
This is a uniform original-core midpoint separation margin, not just a first-order optimality assertion. The same estimate holds with -a.

A stronger fixed-center statement uses the uniform average m_* = (sum_F m_f)/k. Since sin(0.26)>=0.26-0.26^3/6>1/4, at most 1+0.52D <=0.6D <=0.6k chord directions have |a dot u_f|<=1/4. Thus (sum_F |a dot d_f|)/k >= D/10. The maximum contact-midpoint projection is at least each upper endpoint projection minus 1/2. Averaging over f gives
    max_E a dot m_e >= a dot m_* + D/20 - 1/2
for every unit a. By the separating hyperplane characterization of a convex hull, the closed disk of radius r=D/20-1/2 about m_* is contained in conv{m_e:e in E}.

In particular there exist contact weights all at least delta/|E|, where delta=r/(D+r)>0, summing to one with midpoint average exactly m_*. Indeed let p0 be the uniform contact-midpoint average. Both p0 and m_* lie in conv C, so their distance is at most D. The point m_*+delta/(1-delta)(m_*-p0) lies in that disk. Represent it as a convex combination of contact midpoints and mix with delta times the uniform weights. These are positive midpoint weights, not asserted to be the same weights as the earlier positive directional weights.

## 2. Joint (direction, midpoint) first-order test

For a,b complex, move original core sites by z -> z+t(a conj(z)+b z^2) while keeping the rest of the packing fixed after the inherited core isolation. The exact ratio of the new to the old length for pair e is
    |1+t c_e|,  c_e = a P_e + 2 b m_e.
Inactive constraints have strict slack by finiteness. To justify this for the original data, first use the inherited component translations and off-core expansion to isolate C; its only change is a common translation. Translate the polynomial coordinate origin with C so that the same feature values are used. After any sufficiently small core perturbation all cross/off-core inequalities stay strict; choose a global normalization by a scalar close to one. It suffices that the minimum length ratio over E strictly exceed the maximum over F. This creates a same-cardinality configuration of minimum distance exactly one with diameter <D. (Within C inactive pairs remain inactive and global inactive pairs retain strict slack.) The construction does not transfer an exact triangle from another optimizer.

It follows that g(a,b)=max_F Re c_f - min_E Re c_e >=0 for all a,b. Equivalently the two joint convex hulls of (P_e,m_e) and (P_f,m_f) intersect in R^4. This is a simultaneous common-weight constraint, stronger than checking their two separate projections. The test is invariant under changing coordinate origin: a common term in c cancels.

Let eta_C be the strictly positive directional margin from STRICT-CORE-AFFINE-ISOLATION.md. The bounds in Section 1 and |P_e|=1 give
    g(a,b) >= eta_C |a| - 2D|b|,
    g(a,b) > (0.47D-1)|b| - 2|a|      if b!=0.
For the first inequality select extremizers of the directional part and use |m_e-m_f|<=D. For the second select extremizers of the midpoint part and use that the directional terms differ by at most 2|a|. Thus a nonzero weak separator (g<=0) must have a,b both nonzero and
    eta_C |a|/(2D) <= |b| < 2|a|/(0.47D-1).
No uniform lower bound on eta_C is assumed. In particular a pure conformal quadratic perturbation cannot have a weak separator, even without knowing eta_C.

## 3. Exact second-order test on the remaining mixed separators

Suppose g(a,b)=0, write h=min_E Re c_e=max_F Re c_f, and let E0,F0 be the nonempty tie sets. For arbitrary site velocities w_p in R^2, deform by
    z_p(t)=z_p+t(a conj(z_p)+b z_p^2)+t^2 w_p.
The squared length ratio on pair e is exactly
    1+2t Re c_e + t^2 (|c_e|^2+L_e(w)) + O(t^3),
where L_e(w)=2 d_e dot (w_p-w_q)/|d_e|^2. The remainder is a polynomial of degree <=4 and is uniform on the finite active sets. Nonties have a strict order-t gap. If
    min_{E0} (|c_e|^2+L_e(w)) > max_{F0} (|c_f|^2+L_f(w)),
then for all sufficiently small positive t, the normalized deformation strictly shortens the whole n-point packing by the isolation argument. This is a concrete linear feasibility test for w (one strict inequality per E0 x F0). In particular it suffices to take w=0 when the tied contact imaginary parts have strictly larger squared moduli than the tied diameter imaginary parts, since their real parts coincide.

A necessary obstruction at an optimizer is a second-order stress supported on the tie sets. For each (e,f) let A_ef=L_e-L_f and B_ef=|c_e|^2-|c_f|^2. The absence of a solution A_ef(w)+B_ef>0 to the finite system gives, by the strict linear alternative (separation of the affine image B+im A from the open positive orthant), nonnegative lambda_ef not all zero with sum lambda_ef A_ef=0 and sum lambda_ef B_ef<=0. Normalize their sum to one and take row/column marginals alpha_e,beta_f. Then
    sum alpha_e=sum beta_f=1,
    sum alpha_e L_e = sum beta_f L_f (as linear functionals on all site velocities),
    sum alpha_e |c_e|^2 <= sum beta_f |c_f|^2.
Conversely such a stress forbids the strict second-order linear test for this separator. This is actual vertexwise equilibrium, not only the directional certificate. The stress need not be positive on every tie. It does not rule out all higher-order deformations.

## 4. Radial cubic stress moment and localization (independent of mixed separation)

The same first-order separation argument for *arbitrary* velocities, followed by the finite strict linear alternative with B=0, gives nonnegative probability weights on E,F satisfying sum_E alpha_e L_e=sum_F beta_f L_f. This uses original core isolation; no assumption of an infinitesimal flex is needed. Section 3 gives such weights additionally restricted to the mixed-separator ties, if a mixed separator exists.

Fix any real center o and apply the equilibrium identity to w_p=|p-o|^2 (p-o). Write G_e(o)=|m_e-o|^2+2((m_e-o) dot u_e)^2. Expanding at the two endpoints m_e +/- d_e/2 gives L_e(w)/2=G_e(o)+|d_e|^2/4. Therefore every such stress satisfies the exact identity
    sum_E alpha_e G_e(o) - sum_F beta_f G_f(o) = (D^2-1)/4.
The identity holds for every o and for the same weights; in particular it couples position and orientation, not just a Gram moment.

By Jung's planar enclosing-disk theorem choose o with |p-o|<=D/sqrt(3) for p in C. (Only the classical ordinary-math theorem is used here, not a new Lean result.) Then 0<=G_e<=D^2 for every contact, because its midpoint is in the disk and G_e<=3|m_e-o|^2. For contacts with |m_e-o|<=D/4, G_e<=3D^2/16. Let p be the total contact stress weight on the remaining contacts. Dropping the nonnegative diameter term in the identity,
    (D^2-1)/4 <= (1-p) 3D^2/16 + p D^2,
hence p >= (D^2-4)/(13D^2). For D>=160 this is >0.076. This is a necessary weighted outer-contact load, not a cardinality count. It applies to any equilibrium probability stress and hence also to the stresses supported on ties in Section 3.

An independent explicit sufficient condition for strict shortening follows without constructing weights: if
    max_E G_e(o) < min_F G_f(o) + (D^2-1)/4
for any o, then velocity w_p=-|p-o|^2(p-o) has min_E L_e(w)>max_F L_f(w). A small original-core perturbation followed by normalization strictly shortens the n-point packing. This excludes configurations obeying that radial moment separation, irrespective of near-edge arithmetic. The corresponding non-strict necessary inequality holds at every optimizer.

## Limitations / next step

These results are ordinary mathematical proofs and linear alternatives, not Lean-checked geometry. The angular separation, midpoint hull, joint constraints and radial moment identity concern original unit and diameter pairs only; the near nonunit matching may lie outside the core or outside the stress support. They do not give a uniform bound on the irrational/high-denominator edge cover, and they do not imply that the equality-case tie systems are infeasible. The unrestricted original exact triangle target remains open. The concrete next test is to combine the original near-edge matching with the tied-stress localization or with an explicit nonlocal velocity satisfying the strict linear system. 
