# Uniform integer-gap count in a wider energy regime

Continuation of signed_tilted_hinge.md, using the exact square-defect ledger in tilted_stability.md and the joint hinge bound in tilted_joint_gap.md. Same actual C4-free minimum-degree graph hypotheses at every fixed Ramsey offset. No root proof.

## Wider theorem

If along a growing sequence lim E_1 <= 21/100, then at least 1/4-o(1) of the entire adjacency spectrum is nonintegral. This widens the energy regime from 26/125 to 21/100; the sharper narrow-regime result (34.1% total, 9.8% on each sign) from signed_tilted_hinge.md is retained. In particular a sequence with all but o(N) integral eigenvalues must have liminf E_1 >= 21/100. This last bound is conditional on asymptotically integral spectra, not a universal strengthening for arbitrary spectra.

## Proof

The previous ledger applies because E_1 <=21/100<1/4: x>=0, p<x+1/4, and with L=2591/12500,
  (9/5)(x-2/5-1/1350)^2+S+V <= E_1-L <=34/12500.
The square at x=361/1000 equals 1151329/405000000 >34/12500, and at x=11/25 equals 2809/1012500 >34/12500. Both endpoints lie on opposite sides of the center 2/5+1/1350. Hence 361/1000<=x<=11/25. It follows that the limiting clipped trace t=3/2-2x-E_1 belongs to [41/100,3567/6250]. The joint defect bound gives limsup tr(T-T^2)/N <= e=(34/12500)/(41209/390625)=2125/82418.

The general integer-gap lemma says, for 0<=r<=a<=1/2, k an integer:
  if k=0, 4(k-r)^2<=4a^2;
  if k!=0, 4(k-r)^2>=4(1-a)^2.
And for 0<=a<r<=1/2, every integer k has 4(k-r)^2>4a^2. These are sharp elementary distances to the nearest integer and all other integers. They have been separately formulated as finite Lean theorems.

As in signed_tilted_hinge.md pass to a subsequence with r_d=dist(sqrt(d),Z)->r. Use a=19/100 and low threshold 4a^2=361/2500. If r>a, every integer adjacency magnitude eventually has f>361/2500, since the minimum f over integer magnitudes tends to 4r^2. The low count bound then forces nonintegral proportion at least
  1-3567/6250 - e/(361/2500)
    =23311950167/92977806250 >1/4.

If r<=a, the nearest integer magnitude has f tending to 4r^2<=361/2500<3/20, and every other integer magnitude has f>=4(1-a)^2-o(1)=6561/2500-o(1). Thus any integral root in the high set f>=3/20 costs at least 4061/2500-o(1) excess energy. Its normalized multiplicity is at most (21/100)/(4061/2500)+o(1). Subtract this from the high count:
  41/100 - e/(17/20) - (21/100)/(4061/2500)
    =4190242209/16734974900 >1/4.
This covers equality r=a by the high-set branch and is uniform over all sequences because every degree sequence has a subsequence of convergent fractional distance r_d. Both cases use actual graph energy/defect restrictions, not arbitrary independent scalar eigenvalue profiles.

Seven finite scalar declarations in SignedIntegerGap.lean cover the general integer-gap inequalities, the narrow and wide count constants, and the wider degree-mean square budget. The full asymptotic graph transfer remains mathematical. This does not establish unrestricted nonexistence, integrality for any actual large witness, or irreducible factor constraints beyond nonintegral multiplicities.
