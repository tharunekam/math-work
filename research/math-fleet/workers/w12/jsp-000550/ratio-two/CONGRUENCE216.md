# The modulo-216 class and a direct restriction on the original centers

If F(y)=2F(x) comes from disjoint positive equal-LCM blocks of length five, let C,P,P*,G_i be as in OVERLAP72_REVIEW. Then [P−P*] lies in **216 J(Q)**. Moreover the original integer centers themselves satisfy

    3,238,490,244,439,584 divides 7y−8x.

In the original start variables x=n+3 and y=m+3, this is the necessary congruence 7m−8n≡3 modulo that same integer. It does not say that 7y−8x vanishes. It therefore does not exclude the surviving cover.

## Raising the ternary precision

Start from the certified four-generator residue (2,0,1,6) modulo 8, (2,0,1,7) modulo 9, and the 16 possible mod-16 vectors. The old semistable 3-adic component group and two normalized logarithms already force exactly three signed disks modulo 243: (59,42),(140,123),(221,204). targets.py recovers them from the published generator and point tables alone. In particular it does not assume the earlier full matching calculation at three. Enumerate both coordinates of the integral-center equation through modulus 3⁹ in the unit chart, retaining only these three signed disks. Projection to modulus 729 leaves nine smaller signed disks. In each disk the independent PARI genus-two program lifts an actual local point and evaluates its Abelian logarithms modulo 81, using the same translated reference class, derivative estimates and coordinate system as the previous 3-adic computation. The center equation only supplies necessary conditions.

The variation estimates in TWIST7_REDUCTION.md apply with precision six instead of five. At each signed disk j=min(v₃(z),v₃(D'(t)))≤2, and one can use the abscissa or ordinate as local parameter by that document's two integral expansion arguments. Either way both logarithms vary by a multiple of 3^(6−j), hence by a multiple of 81. Thus the normalized logarithms, divided by 3, are constant modulo 27 throughout each disk. Representatives alone would not prove that coverage. The generator logarithms are the same as the previously checked values modulo 81.

For each of 16 possible dyadic vectors, enumerate all 81 lifts of the common ternary vector modulo 27. At 53,211,479,617, rebuild all original center residues, positive-oriented four-edge lifts, and the complete primary subgroups of the good Jacobian. For a given prime the dyadic and ternary images must come from the *same signed local point*. The tuple count falls from 1296 to 432, 144, 96 and 32; the normalized 3-adic logarithm leaves 16. Each surviving ternary vector equals (2,0,1,25) modulo 27. The independently coded finite-group membership calculation verifies these counts and all 16 final positions. The exact overlap point is a positive control. Together with the established residue modulo eight and the exact divisor of P*, this is [P−P*]∈216J(Q).

## Translating the answer into ordinary integers

After the mod-27 Jacobian restriction, the signed 3-adic disks at level 729 are (140,366),(383,609),(626,123). They all have t≡140 modulo 243, the residue of 8/7. At two the fixed mod-eight Jacobian vector, normalized dyadic logarithms and half-mask leave eight disks modulo 256, each with t≡24 modulo 32, again the residue of 8/7. A direct integer enumeration of the center and ordinate equations on these disks also gives
(x,y)≡±(7,8) modulo 32 and separately modulo 81. Those two signs need not agree.

Using the same finite tables, take every surviving mod-16 vector together with the required ternary class, and project to actual signed centers. At each of 37,53,211,823,1223 only one signed direction remains, the reduction of the genuine overlap. These primes do not divide seven, and the reduced direction is finite. Consequently each divides 7y−8x. The dyadic and ternary directions give divisibility by 32 and 243 respectively. Their product, with the five distinct odd good primes, is 3,238,490,244,439,584. The Lean finite check confirms the intersection and the Chinese remainder step independently of the point-table generation.

Equality on the overlap line cannot produce a disjoint block: writing x=7h and y=8h gives
F(8h)−2F(7h)=−6h(h²−1)(141h²−4).
For positive integral h this vanishes only at h=1. Every hypothetical disjoint solution therefore has a nonzero multiple of the displayed number as its value of 7y−8x. This local restriction and the much larger earlier denominator exclusion have different content; neither is a global height upper bound.
