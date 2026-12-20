# Uniform descent in the 143 assigned A330073 classes

Write y = 3125q+r. Whenever the coefficient a is divisible by five, the residue of aq+b modulo five is fixed for all q. If b is divisible by five, take one original iterate and replace (a,b) by (a/5,b/5). Otherwise take two original iterates and replace it by (a/5+a,b/5+b+1). At a ≤ 3125 and b < r the resulting value is strictly smaller than y, for every q ≥ 0.

An independent integer recurrence starting from (3125,r) first reaches the stopping criterion after seven original iterates in 80 classes and after nine original iterates in 63 classes. The maximum number of compressed steps is five. The attached certificate is keyed by residue and records every intermediate pair and iteration count. All 143 residues are distinct and are extracted from the first list in upstream parent blob 43b3d2c2dbbcd0565732d1d94a3d2a3466439379.

The parent table is due to @EtienneLefranc. The uniform affine proof follows the five-step certificate and soundness lemma from @manolosake's PR #220391 for 144 disjoint residues. That sibling and the unresolved complement in the present branch are outside this claim.
