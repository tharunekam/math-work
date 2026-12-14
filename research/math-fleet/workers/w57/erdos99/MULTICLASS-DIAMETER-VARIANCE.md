# Multiclass angular variance and original pure-diameter survival

2026-12-14, w57 supporting checkpoint. Independent extension of the two-class integration in SECOND-ORDER-TRACK-STRESS.md. This concerns original coordinates and actual global diameter optimality. It does not assume that near-unit diagonals have already become unit.

## 1. Exact classwise integration

Let p_i be a finite original one-separated planar configuration of diameter D>1 with connected unit-contact graph. Partition its original unit edges into r classes. Assume every class indicator integrates: there exist planar positions P_{i,h}, 1<=h<=r, such that p_i=sum_h P_{i,h}, and for every unit edge i,j in class h,
    P_{j,h}-P_{i,h}=p_j-p_i,
    P_{j,k}-P_{i,k}=0 for k != h.
These positions exist if for each class its oriented original unit vectors sum to zero on every closed contact walk: integrate each indicator separately along paths, assigning the original root coordinate among the class maps. In particular this is automatic on rhombi for opposite-edge classes; other bounded face walks must still be checked.

For arbitrary real angular velocities lambda_h define the exact motion
    p_i(t)=sum_h R_{t lambda_h} P_{i,h}.
Every original unit edge belongs to one class, and its vector becomes exactly R_{t lambda_h}(p_j-p_i). Thus its length stays exactly one.

For an original active diameter chord f, let a_h=P_{j,h}-P_{i,h}, d=p_j-p_i=sum_h a_h, |d|=D, and write
    p_h=d dot a_h / D^2, q_h=d dot J a_h / D^2.
These are real signed longitudinal and transverse fractions, with sum p_h=1 and sum q_h=0. They are orientation independent. Assume for every active diameter chord the first derivative condition
    sum_h lambda_h q_h <= 0.
For a neutral chord (equality), define its signed variance
    V_f=sum_h p_h lambda_h^2 - (sum_h p_h lambda_h)^2.
The expansion of the moving squared diameter chord is
    |d(t)|^2/D^2 = 1 - t^2 V_f + O(t^3)
on a neutral chord. Indeed d'(0)=J sum lambda_h a_h and d''(0)=-sum lambda_h^2 a_h. Neutrality implies sum lambda_h a_h is parallel to d, with coefficient sum p_h lambda_h. Therefore the quadratic coefficient is exactly -V_f. On a nonneutral active diameter chord the first-order coefficient is strictly negative.

In particular if p_h>=0 for all classes on a neutral chord then
    V_f = sum_{h<k} p_h p_k (lambda_h-lambda_k)^2 >=0.
This follows by expanding the square and sum p_h=1. It is strictly positive if two positive fractions carry unequal angular velocities. If every neutral chord has positive variance, the motion strictly shortens the diameter for all sufficiently small positive t while preserving all original unit lengths; nonunit pairs have finite strict slack, as do nondiameter pairs. This contradicts original global optimality.

## 2. Distinct line classes: zero variance gives an exactly pure chord

Now require each class to consist of all unit contacts in a particular unoriented line direction, with the r line directions distinct. Thus each a_h is parallel to that line, even when negative integer counts occur; this follows from the connected path integration above. Require also the angular velocities lambda_h to be pairwise distinct.

For a neutral chord with every p_h>=0 and V_f=0, the variance identity shows that exactly one class H has p_H=1 and all other p_h=0. Any nonzero a_h with p_h=0 is perpendicular to d. There is at most one line class K perpendicular to d, since line directions are distinct. If no such nonzero a_K exists, then a_H=d, so the chord is pure. Otherwise necessarily K != H and a_H+a_K=d. Let q_H+q_K=0 be the transverse cancellation. Neutrality gives lambda_H q_H+lambda_K q_K=0. Since lambda_H != lambda_K, both q_H and q_K vanish. But a_K is perpendicular to d and q_K=0 implies a_K=0, a contradiction. Thus a_H=d and every other a_h is zero in all cases. Its exact moving chord is R_{t lambda_H}d, of unchanged length D.

**Multiclass survival theorem.** Assume in addition the original configuration is triangle-free and globally optimal. If the classwise integration and pairwise distinct angular velocity assumptions hold, all active diameter derivatives are nonpositive, and every neutral chord has all p_h>=0, then at least ceil(D) original diameter chords are pure in a single line class. In particular r>=ceil(D).

Proof: all nonneutral chords shorten at first order, neutral positive-variance chords shorten at second order, and every other neutral chord is exactly pure as just proved. All original unit lengths are preserved, no originally nonunit pair reaches one, and no nondiameter pair reaches D for sufficiently small positive t. If no chord survives, this is a diameter-shortening competitor, contradicting global optimality. Otherwise the perturbed configuration is itself a triangle-free optimizer of the same n and diameter D. The previously accepted diameter multiplicity theorem (W57.ChordCount.exists_connected_core_with_many_diameters, run 47478956837) gives at least ceil(D) distinct active diameter chords there. These labels are exactly the original pure chords. Two different unordered diameter pairs cannot have the same unoriented direction: orient both displacements as D u; if their midpoints differ by z, the two crossed distances have squared lengths |z+D u|^2 and |z-D u|^2. Both <=D^2 force z=0 by addition, making the pairs identical. A pure chord is parallel to its line class; hence at most one pure chord per class. End proof.

This is a stronger conditional obstruction than a strict first-order test: at an optimizer with r<D, any integrated pairwise-distinct angular velocity with B lambda<=0 must have a neutral diameter chord with at least one negative longitudinal class fraction. Alternatively such an angular velocity does not exist. It is not enough to have many compressible near-rhombus angles; one must control the signed class counts in the actual diameter displacements and the line-class closure equations.

## 3. Residual linear correction without nonnegativity

For general integrated classes and first-order nonincrease, suppose V_f>=0 on all neutral chords. For any vector eta of angular accelerations, use rotations through t lambda_h+t^2 eta_h. On a neutral chord the quadratic coefficient normalized by D^2 becomes
    -V_f+2 sum_h eta_h q_h.
Consequently if some eta has sum eta_h q_h<0 on every zero-variance neutral chord, multiplying eta by a sufficiently small positive number preserves negativity on every strictly positive-variance neutral chord and gives strict diameter shortening. If the zero-variance set is empty, eta=0 suffices. By the finite-dimensional strict alternative, global optimality thus forces a nonzero nonnegative dependence among the q rows of zero-variance neutral chords whenever all neutral variances are nonnegative. This residual dual is supported only where the variance test fails to give strict contraction, rather than on all original active chords.

All of the above is written mathematics. No independent review or full Lean verification is claimed. The full original exact-triangle problem remains open; the bulk high-denominator matching has not yet been shown to force the stated class closure, velocity feasibility, or nonnegative fractions.
