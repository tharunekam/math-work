# Second-order track-stress gap and two-class diameter survival

2026-12-14. Supporting w57 mathematical checkpoint, not a proof of the root. This strengthens LINEAR-TRACK-CLOSURE-DIAMETER-TEST.md: nonpositive first-order diameter variations can suffice, without a strict first-order solution.

## 1. Explicit quadratic gap test

Let p_i be a finite original one-separated configuration of diameter D>1. Let J denote rotation by pi/2. Suppose vertex velocities v_i have differences v_j-v_i=lambda_e J(p_j-p_i) on every original unit contact e. (Thus all unit derivatives vanish.) For every original diameter chord f=(i,j), suppose B_f=(p_j-p_i) dot (v_j-v_i)<=0. Call a diameter chord neutral when B_f=0. On a neutral chord there is a unique real gamma_f with v_j-v_i=gamma_f J(p_j-p_i). Both lambda and gamma are independent of orienting the pair.

**Gap test.** If real a<b satisfy that no original unit lambda_e is in (a,b), but every neutral diameter gamma_f is in (a,b), the configuration is not globally optimal.

Proof: take the polynomial motion
    p_i(t)=p_i+t v_i+t^2 [(a+b)/2 Jv_i + ab/2 p_i + epsilon p_i].
For a unit contact the linear coefficient in the squared distance is zero, and its quadratic coefficient is
    lambda_e^2 -(a+b)lambda_e+ab+2 epsilon
    = (lambda_e-a)(lambda_e-b)+2 epsilon.
This is >=2 epsilon. For a neutral diameter chord the quadratic coefficient divided by D^2 is
    (gamma_f-a)(gamma_f-b)+2 epsilon.
Since the neutral set is finite, choose epsilon>0 so the latter is strictly negative for every neutral chord; if the set is empty take any epsilon>0. All other original diameter chords have strictly negative linear coefficient. The finite slack pairs, distinctness, and these strict leading coefficients guarantee a common sufficiently small t>0 for which every distance exceeds or equals one and every distance is strictly below D. If the exact minimum-one convention is required, rescale by the reciprocal of the new minimum (<=1). This preserves cardinality and strict diameter shortening. No nonlinear track closure is needed. End proof.

More generally let q(x)=x^2+ux+w. The same argument with acceleration -u/2 Jv_i+w/2 p_i proves strict shortening if q(lambda_e)>=0 for all unit edges and q(gamma_f)<0 for all neutral diameter edges, after increasing w by a sufficiently small positive number. This is an exact necessary obstruction for every original first-order unit-preserving, diameter-nonincreasing motion. It depends on the actual contact and diameter spins, not just the angular signs of near rhombi.

## 2. Two-class integration and hereditary diameter survival

Suppose the same first-order hypotheses hold and all original unit spins belong to two distinct levels a,b. Normalize the velocity by replacing it with V_i=(v_i-a Jp_i)/(b-a). Then every unit spin is 0 or 1; diameter derivative signs are unchanged, and neutral diameter spins become g_f=(gamma_f-a)/(b-a). Set P_i=-JV_i and Q_i=p_i-P_i. For unit edges, either P_j-P_i=0 and Q_j-Q_i=p_j-p_i, or P_j-P_i=p_j-p_i and Q_j-Q_i=0. Thus the exact motion
    p_i(t)=R_t P_i+Q_i
where R_t is planar rotation through t, preserves every original unit distance exactly. No higher order closure is necessary, even across nonrhombic faces, since the P_i,Q_i were already integrated vertex positions. The derivative at t=0 is V_i.

For a neutral original diameter chord with displacement d, P_j-P_i=g_f d, Q_j-Q_i=(1-g_f)d, hence exactly
    |p_j(t)-p_i(t)|^2 = D^2 [1-2 g_f(1-g_f)(1-cos t)].
For 0<g_f<1 this is strictly smaller than D^2 for small nonzero t; for g_f=0 or 1 it stays exactly D^2; outside [0,1] it grows. Nonneutral original diameter chords shrink for sufficiently small positive t. Every originally nonunit pair remains >1, and every originally nondiameter pair remains <D, for a common sufficiently small t by finiteness.

**Survival theorem.** Assume the original configuration is triangle-free and globally optimal, and every neutral diameter spin lies in [a,b]. Then at least ceil(D) distinct original diameter chords have zero first derivative and spin in {a,b}. Indeed the exact motion just constructed produces a full-cardinality one-separated configuration of diameter <=D. If no diameter survives, it contradicts global optimality. Otherwise the resulting configuration has diameter D and is itself a global optimizer. It remains triangle-free because no initially nonunit pair can become unit, and all originally unit pairs stay unit. Apply the previously native-accepted original diameter multiplicity theorem (W57.ChordCount.exists_connected_core_with_many_diameters, run 47478956837) to the resulting optimizer. Its active diameter labels are exactly the original neutral endpoint-spin labels, so their count is >=ceil(D). No assertion that its coordinates equal the original is made.

This also works with a slackened mobile complement and an integrated velocity on the retained original skeleton if every pair involving the complement already has strict slack at both bounds and every original unit contact of the realized configuration belongs to the skeleton. Keep mobile sites fixed; use the same finite continuity argument. The count is of surviving original diameter labels within the skeleton.

## 3. Necessary second-order stress moment identity (general levels)

For arbitrary first-order unit-preserving and diameter-nonincreasing v, let N be the neutral original diameter set. At a global optimizer N cannot be empty. For each unit edge write U_e(w)=u_e dot (w_j-w_i), and for f in N write T_f(w)=d_f dot(w_j-w_i). A second-order correction w with
    2 U_e(w)+|v_j-v_i|^2>0   for every unit edge,
    -2 T_f(w)-|v_j-v_i|^2>0  for every f in N
would give strict improvement along p_i+t v_i+t^2 w_i. The finite slack argument is the same as above. Consequently the affine subspace of these expressions is disjoint from the open positive orthant. Finite-dimensional separating hyperplane theorem gives nonnegative weights alpha_e,beta_f, not all zero, satisfying
    sum alpha_e U_e(w)=sum beta_f T_f(w) for every w,
    sum alpha_e lambda_e^2 <= D^2 sum beta_f gamma_f^2.
Proof of sign: choose the separating functional nonnegative on the positive orthant; its value on the affine subspace is constant (otherwise unbounded above along a line) and <=0 (infimum over the open orthant is zero).

Test the linear equilibrium equality with w_i=p_i to get sum alpha_e=D^2 sum beta_f. Thus beta has positive total mass, and alpha also does. Test it with w_i=-Jv_i to get sum alpha_e lambda_e=D^2 sum beta_f gamma_f. Normalize by the common positive mass, assigning probability alpha_e/(D^2 sum beta) to unit spins and beta_f/sum beta to neutral diameter spins. Then the means are equal and the unit-spin second moment (and variance) is at most the neutral diameter-spin second moment (and variance).

In particular the neutral diameter support cannot lie wholly in any one open gap of the unit-spin levels: for q(x)=(x-a)(x-b), the inequality on second moments and the equality on first moments give E_unit q <= E_diam q, impossible if q>=0 at every unit level and q<0 at every neutral diameter level. This independent derivation makes explicit that the stress may depend on v and may omit many original contacts or diameters. It is not a claim of a unique or strictly positive stress.

## 4. Exact remaining obligation

The verified bulk near-diagonal matching and common angular phase cut do not yet produce an integrated first-order motion with the required weak diameter signs or control of the neutral spins. The new survival theorem gives a concrete stronger test for two-class linearly closed motions: exclude all outside-interval neutral spins and show fewer than ceil(D) endpoint-spin chords. The general gap criterion works without two-class closure. Neither criterion is asserted to hold automatically for actual large optimizers. All results here are written mathematics, not Lean-accepted geometric declarations. The universal original exact triangle remains open.
