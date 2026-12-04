# Large excess parts in the projected LCMs

Let Delta=m-n and H=m+n+k+1. Take the LCMs L_D,L_H of the two blocks
Delta+s,H+t for |s|,|t|<k, and set G=gcd(L_D,L_H). Their gcd contains
the gcd of the original interval LCMs. Polynomial crossing identities
give an explicit coefficient-only bound on additional shared factors,
apart from at most floor((k+1)/2) classified exceptional linear terms.

If the original later LCM divides the earlier, k>=5 and
log m>120k^2 log(3k), both L_D/G and L_H/G exceed m^(k/10).
Each has more than k/11 distinct excess prime bases; the sets are
disjoint. Under primitive degree and a stronger height hypothesis,
the neighboring shifts satisfy further explicit bounds, with the
odd reflected resonance handled separately.

These necessary conditions show original divisibility does not
propagate to the two projected LCMs. They do not contradict original
equality. The25-cell CRT control has the correct periodic defect
ratio and shared-prime grid but unequal true original LCMs.

* [Mathematical proof](../descent/sources/search2/original-projected-lcms/PROJECTED_LCMS.md)
* [Neighboring-shift refinement](../descent/sources/search2/original-projected-lcms/NEIGHBORING_SEPARATIONS.md)
* [Independent proof review](../descent/sources/root/PROJECTED_LCMS_REVIEW.md)
* [Actual finite-control replay](../descent/sources/root/checkpoint14-replay/projected-lcms.receipt.json)

The unbounded conclusions use the reviewed proofs. Finite controls
check identities and implementation, not all possible counterexamples.
