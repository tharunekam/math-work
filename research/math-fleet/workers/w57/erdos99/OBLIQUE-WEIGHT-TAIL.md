# Small oblique weights are locally scarce on stable nested tracks

2026-12-11 UTC; w57 generation 3, run w57-erdos99-20261205. Conditional written mathematics, not independently reviewed or Lean-formalized. Inputs: NORMAL-CONE-TRACK-SPINE.md, POINTED-TRACK-ACCELERATION.md, OBLIQUE-STRESS-RESIDUAL.md, and the minimal original-coordinate full-cardinality P-core. This is an independent geometric estimate on the *actual* chord-specific oblique weights, not a property of the abstract threshold quotient.

## 1. Setup and a terminal in every band

Take r nested exterior pure cuts of the actual original-coordinate P-core, oriented coherently from band 0 to band r. Assume their directions are contained in a common open semicircle and are close to a non-event reference axis u; set v=Ju. Use the stable normal-order family of NORMAL-CONE-TRACK-SPINE: the band labels increase on each of the two reference normal semicircles (in opposite cyclic orders), including the extreme transition vertices. All original diameter directions are nonneutral at v. For each cut j use the bisector-scaled oblique covector n_j of OBLIQUE-STRESS-RESIDUAL. Its positive incidence weights are d_ej=s_ej w_e dot n_j>=1/2.

Every band contains a diameter terminal. Indeed the two end bands have just one crossing contact direction: test its perpendicular event and use strict directional reachability. An interior band is bounded by cuts j and j+1; since their oriented contact directions are in a common semicircle, one can choose a projection direction between their perpendicular events such that the crossing contact arcs on BOTH boundary cuts point into the band or BOTH point out. If the two directions coincide, omit both contact classes at the common event. All crossing unit pairs of the band belong to these cuts. Strict directional reachability requires an opposite diameter arc (or both at equality), hence a terminal in the band. This reasoning does not require the two cuts to be angularly consecutive among all cuts, nor the contact-direction sequence to be monotone.

## 2. Chord-local tail bound

Fix an original diameter e crossing some of the cuts. Orient e=(x,y) from its lower band to its higher band. Write w=y-x, |w|=D. For a real T satisfying

    1/2 <= T <= D/2,    |w dot v| > 2T,

we prove

    #{j in J_e : d_ej <= T} <= 6T+3.                       (1)

At any counted cut j, let m_j be the unit bisector of its consistently oriented crossing diameter cone of width omega_j<pi; n_j=m_j/(m_j dot u_j). Since m_j dot u_j<=1, w dot m_j<=T. The absolute angle between w and m_j is at least arccos(T/D). Choose the extreme crossing diameter vector w' on the opposite side of m_j. Its angle from m_j in that opposite sense is omega_j/2, at least as large as the absolute angle of w. Therefore the mutual angle between w and w' is at least 2 arccos(T/D) and less than pi, giving

    |w+w'| <= 2T.

Orient w'=x'-y' from the low side of cut j (y') to the high side (x'). Apply the crossed-midpoint estimate from POINTED-TRACK-ACCELERATION to the two actual ordered diameter pairs (x,y) and (x',y'), with vectors w and -w'. It gives

    |x-x'| <= 2T,    |y-y'| <= 2T.

Moreover w dot v and w' dot v have opposite signs, because |(w+w') dot v|<=2T<|w dot v|. Thus x and x' have outward diameter normals in the SAME reference normal semicircle, and y and y' in the other semicircle. The angle between the outward normals in each pair is at most 2 arcsin(T/D)<=pi/3.

Along the convex hull arc between the vertices in each of these short normal intervals, all edge outward normals belong to that interval: the terminal normals strictly expose their vertices and convex polygon normal order is monotone. In particular all edge tangents make angle at most pi/6 with the midpoint tangent direction of that interval (choose its orientation along the arc). The length of the arc is at most its endpoint chord length divided by cos(pi/6), hence <=4T/sqrt(3)<3T. Every edge of the hull between distinct vertices has length at least one, by original separation. Each such short arc therefore contains at most 3T+1 terminal vertices, including its endpoints. This argument does not replace the exterior unit walk by a hull path: only the cyclic order of its marked terminal occurrences is used.

If the counted set is empty there is nothing to prove. Otherwise let j_min and j_max be its least and greatest cut indices. Choose the witness x' from cut j_max and y' from cut j_min. In the x-reference semicircle, the hull arc from x to this x' covers every terminal whose band lies between j_min and j_max-1, because the band labels are monotone, x has band <j_min, and x' has band >=j_max. In the other reference semicircle, the arc from the chosen y' to y covers every such terminal, since y' has band <j_min and y has band >=j_max. These assertions concern terminals with a diameter normal of the indicated sign; a transition vertex can have both signs but belongs to an extreme band. Every intervening band has a terminal by Section 1, so the number of intervening bands j_max-j_min is at most 2(3T+1). The number of counted cuts is at most j_max-j_min+1. This proves (1), without assuming that the counted cuts form a contiguous interval.

## 3. Improved axial loss for a stable family

Suppose |v_j-v|<=C/D for all selected cuts, with a fixed positive C (e.g. C=10 if the reference angle lies in the given interval of width 10/D; C=11 also covers a sufficiently close outside reference). Assume a real B satisfies 2<=B<=D. For a nonaxial chord |w dot v|>=B use T0=B/4. Let N(t) count incidences with d_ej<=t. By (1), N(t)<=6t+3 for 1/2<=t<=T0. Since every weight is >=1/2, the exact summation-by-parts identity (sum the elementary integrals for each weight) gives

    sum_{d_ej<=T0} 1/d_ej
       = N(T0)/T0 + integral_{1/2}^{T0} N(t)/t^2 dt
       <= 12+6 log(2T0).

The other incidences contribute at most r/T0. Write p0=(w/D) dot v and q0=(w/D) dot u. Because the chord is oriented in band order all its crossing incidences have sign +1. For c=q0/p0, the unit-vector determinant identity gives

    |q_ej-c p_ej| = |sin(angle(v_j,v))|/|p0|
                  <= |v_j-v|/|p0| <= C/B.

Hence the oblique residual of every nonaxial chord satisfies the explicit bound

    R_e <= (C^2/B^2) [12+6 log(B/2)+4r/B].                 (2)

This improves the earlier crude uniform half-mass estimate when a stable nested family is macroscopic. In particular choose

    B = max(2, (16 C^2 r)^(1/3), 2 C sqrt(12+6 log(D/2))).

Provided B<=D, the two terms on the right of (2) are each <=1/4, so R_e<=1/2<1 for every nonaxial chord. Impose one transverse equation on each axial chord |w dot v|<B. Orient their diameter vectors into the angular interval about u of width 2 arcsin(B/D). Original oriented diameter-vector separation gives at most floor(2D arcsin(B/D))+1 <= pi B+1 such pairs. Applying the weighted residual rank theorem to this subspace now yields

    k_cross >= r - pi B.

Here k_cross counts distinct actual original crossing diameter pairs, not quotient arcs. In particular for a stable nested coherently oriented near-parallel family r=Theta(D), fixed C, the loss is O(D^(1/3)+sqrt(log D))=O(D^(1/3)), improving the earlier O(sqrt D) loss ON SUCH A STABLE FAMILY. The previous signed nonnested estimate still applies to the entire qualifying narrow family, with its original larger error. No factor-free extension of the new estimate to the whole family is claimed. The incidence scarcity argument relies on the shared reference normal ordering, nonaxial witness condition, and terminal presence in every intervening band.

## 4. Scope

This proves a stronger conditional diameter budget, not a forbidden actual number of tracks. It does not establish enough pure cuts from the >n/19 (or stronger later) original nonunit matching, nor eliminate the off-core branch. In particular no claim is made about the global optimizer's minimum distance after replacing sites by a new minimizer. The P-core argument remains a full-cardinality original-coordinate conditional deformation. The geometric counting and logarithmic integration have not been compiled in Lean.
