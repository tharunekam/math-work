# A direct angular proof of the nine-pin classification

For nine sites on a circle with at most eight positive chord lengths, run the gap-rank procedure in eight-angular-charts.md on words of length nine. Up to rotation and reversal there are 394,009 surjective words, yielding 407,222 visited cone sections and 1,459 terminal sections. Of these 25 have two rays, while the remainder are single-ray sections. Each two-ray section gives, up to rotation and reflection or a change of step parameter, one of three models:

* Nine consecutive powers of one point of the unit circle (22 sections).
* Three complete equilateral triangles in a progression of triangle cosets (two sections).
* Two regular pentagon cosets with one vertex removed (one section).

Every single-ray host has order at most eighteen. Beyond order seventeen there are eight affine orbits in the regular 18-gon. For nine pins to use at most eight distances there, the ninth possible chord step cannot occur unless a different step is absent. If its quotient set is aperiodic of size seventeen, symmetry forces the single missing quotient to be −1. More directly, each of the eight listed exceptional pin sets can be checked to have no antipodal pair; multiplication of indices by a unit preserves the antipodal quotient. Thus the existing punctured-18-gon checker applies unchanged. The other single-ray cases are treated by the regular-host theorem and the three two-ray models by the exact univariate extension calculations in nine-concyclic-at-thirteen.md.

This supplies a second derivation of the angular structure used for nine-site rigidity without appealing to the critical-pair theorem. The nine-site extension bounds and the seven- and eight-site angular calculations are distinct numerical checks. The script runs on integral polyhedral cones. It throws if a normalized terminal section needs more than two rays.
