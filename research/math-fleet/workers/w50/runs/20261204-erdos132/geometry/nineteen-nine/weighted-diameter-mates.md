# Three weighted minimum neighbors and their diameter mates

WeightedDiameterMates.lean has three complete scalar exports. The main theorem takes three minimum-length neighbor vectors, nonnegative weights summing to one whose weighted neighbor vector is zero, their three diameter mates in the unit disk, and the diameter bound on all mate pairs. It excludes these data when D²=1+t²+2ht and D²<3h².

Each paired diameter gives W_i·B_i≤-ht. Weighting and summing gives the same upper bound for the total projection. If m is the weighted mate mean, the variance identity gives Var(B)=sum over i<j of weight_i*weight_j*|B_i-B_j|². The pair-product bound therefore gives3Var(B)≤D².

The source uses the nonnegative sum of weighted squares of t(B_i-m)+hW_i. Its exact expansion is t²Var(B)+2th*Projection+h²t². The preceding bounds make three times this sum at most t²(D²-3h²), which is strictly negative.

This avoids square roots in the scalar contradiction. The separate minimum-contact geometry module supplies positive weights from the three old neighbors' angular separation. The finite-set argument then bounds every outsider's old minimum degree by two.

All three declarations have zero proof holes and zero custom axioms. Native compilation and axiom reports remain pending. The source is separate from the held native verification batches.
