# Unrestricted signed terminal descent on five nonaxial first-column classes

Let F denote the last nonempty sphere for the original signed generators S,S⁻¹,T,T⁻¹ of SL₂(ℤ/n), n≥4. If the first columns of F occupy at most five quarter-turn classes [v]={±v,±Sv} besides [e₁], then the preceding original sphere contains at least |F| elements. The assertion allows arbitrary terminal population and arbitrary modulus.

The even bipartition and the recorded small odd walks allow us to assume n odd, n≥19. Use the preceding proofs four-nonaxial-classes.md, four-slope-terminal.md and six-label-rotation-repair.md. No generic classes is the four-line theorem at slope 1. Two reflected pairs of generic classes leave room for at most one special class, handled by the six-rotation theorem. It remains to treat one generic reflected pair plus at most three special classes, where a special class is a scaled axis or a scaled diagonal. With at most two special classes the four-class theorem already applies.

Nonunit lower-left sheets double by a right translation as in the three-class theorem. In a unit sheet with lower-left entry c, use normalized diagonal coordinates (x,y)=(a/c,d/c). The generic pair may contribute one opposite pair. A scaled axis and scaled diagonal add 0 and ±1 only at their own scale. On marked c²=±1 the two axes cannot contain terminal points, so the protected four-label argument leaves x=0 available for the marked triangular rotation targets.

If no unmarked triangular coset occurs, the preceding arguments double all sheets with at most four labels. Five labels require an axis and diagonal at the same scale. Only one such unprotected scale is possible since it uses two of the three special classes. Its x=0 and y=0 sources use themselves and their respective disjoint rotated triangular coordinates at |c| and |c⁻¹|. These cosets contain no triangular source, and the marked cosets have different scale. Every remaining corner subset of {±1,±v}² doubles outside both axes by the four-class proof. This handles arbitrary population in that case.

## The four unmarked triangular cosets

Suppose there is an unmarked upper triangular terminal matrix with diagonal a,d=a⁻¹, a≠±d. Its two distinct scaled axes consume two of the three special classes, so there is only one such reciprocal pair. Marked cosets remain disjoint. The four cosets with first diagonal entry ±a,±d all carry the same sign-symmetric set A of upper-right residues. Put k=|A|≥1, ε=1 if 0∈A and zero otherwise, K={0,±a,±d} and L=|A+K|. Inside the four triangular cosets there are 4L distinct closed targets. Rotating supplies along the two axes in each of the four c′=±a,±d sheets the actual residue set A for the remaining diagonal coordinate, overlapping at their origin exactly ε times. These 4(2k−ε) additional targets are distinct from the triangular ones. Together their surplus over twice the 4k triangular population is 4(L−ε).

Write W_c for the set of possible actual diagonal entries in one of these sheets, divided by a and using the units of a for both signed scales. The c′=a translation step is then 1, and the c′=d step is x=d/a. Each actual source set is a subset of W_c², by the marking symmetries. Use only those five closed translation moves whose targets are unoccupied by the axes already counted. Let δ_c be an upper bound on the number of unmatched source copies after giving each point of W_c² two copies and matching to distinct allowed targets. Restriction to any actual subset loses at most δ_c copies. The two signs of each scale agree, so the single inequality

    δ_a + δ_d ≤ 2(L−ε)

suffices. All sheets outside this reciprocal group use the four-label or protected doubling, since a fifth label away from these scales would need both an additional axis and an additional diagonal.

With the exception discussed below, each partner sheet has either ≤3 labels of the form {0,±u}, or five of the form {0,±1,±v} in units of its own translation step with v≠±2. The verifier checks for all those shapes that every source copy can be matched without axis restrictions, and that forbidding both entire axes leaves at most six unmatched copies. To reduce all moduli to finite types, choose the centered positive t for a sign pair. For three labels the gaps are t,n−2t,t. For five labels, with 1<t, the gaps are 1,t−1,n−2t,t−1,1. In closed radius one, each gap matters only as 1, 2, or ≥3. The central gap n−2t is odd. Substitute 10 for a long side gap and 21 for a long central gap. The labeled neighborhood, including both numbered axes, is unchanged; a representative below 19 has only short gaps and cannot arise. This gives the finite matching calculation in verify-five-nonaxial-classes.py.

For k≥5, Kneser's theorem gives L≥9, and so 2(L−ε)≥16, comfortably covering 6+6. For k≤4 the same small-sumset bound gives L≥k+4. The unrestricted matching loses at most 2k−ε targets in each sheet on reserving only the two actual A axes. Therefore δ_a+δ_d≤4k−2ε≤2(k+4−ε)≤2(L−ε).

## The contiguous five-label exception

A terminal partner sheet with all possible labels W_a={−2,−1,0,1,2} (renaming a,d if necessary) requires the third special class to be the scaled diagonal at |a|, and the unique generic pair to have coordinate magnitudes {|a|,|2a|}. These exhaust all nonaxial classes. At the reciprocal scale |d|, the only candidate diagonal label is zero unless d=±2a, in which case the labels in units of a are {0,±1} with translation step ±2. A singleton leaves at most two unmatched copies; the latter three-point case also leaves at most two after reserving both axes. Its normalized positions ±1/2 are the antipodal pair of adjacent labels and the same finite gap certificate applies.

On the main square [-2,2]² the unrestricted matching has deficiency 5 (50 copies compete for 45 actual targets). Write A₀ for the elements of A/a inside [-3,3], k₀=|A₀|. Only the corresponding 2k₀−ε axis slots occur in the closed neighborhood of the square. Removing them increases deficiency at most by their number. Thus δ_a+δ_d≤7+2k₀−ε.

For k₀≤3 the usual Kneser bound L≥min(k+4,9) gives L≥k₀+4. For 4≤k₀≤7, apply Kneser to A₀ and K/a. With trivial stabilizer the bound is k₀+4. Suppose the stabilizer H is nontrivial and proper. K meets at least three H-cosets (zero and the two signs of a unit in the proper odd quotient). If |H|≥5 this gives at least fifteen sum elements; if |H|=3, A₀ meets at least two H-cosets, giving at least twelve. A full stabilizer gives n≥19. In each case L≥k₀+4. It follows that

    7+2k₀−ε ≤ 2(k₀+4−ε) ≤ 2(L−ε).

This completes the signed terminal comparison for all five-class arrangements. The sixteen possible sign-symmetric masks of [-3,3] independently give deficiency exactly 5+2k₀−ε. The first inequality needs only the upper bound obtained by removing matched targets, so this finite equality is stronger than required. The argument uses terminal symmetry and marked predecessor exclusions, but imposes neither a bound on |F| nor any specified distribution of the individual terminal points inside these sheets.

The hypothesis holds at 129 of the 187 odd levels with complete original coordinates, including 32 with more than 36 terminal endpoints. The two levels with exactly five nonaxial classes are n=19 (12 terminal endpoints) and n=235 (32).
