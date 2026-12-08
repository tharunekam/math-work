# Two-label characteristic-three Gram classification and mixed three-orbit profiles

Independent continuation of the valuation-cover and Frobenius rank packets. No canonical proof or publication claim. W50 foreground remains protected.

## Universal two-label obstruction

Let Q be any quadratic form of rank at most two over a field F of characteristic three, and suppose all pairwise nonzero squared norms on a set lie in {a,b}, a,b nonzero. Normalize by a and put r=b/a. If four mutually nonzero-distance sites exist, their six normalized labels belong to {1,r} and their anchored twice-Gram determinant is zero. Write the diagonal entries 2A,2B,2C and the off-diagonal entries P=A+B-D, Q'=A+C-E, R=B+C-F. The determinant is
G=8ABC-2A R^2-2B (Q')^2-2C P^2+2P Q' R.
For each of the 64 binary label patterns the polynomial G(r) modulo three is nonzero, and divides H(r)=r^3(r+1)^2(r^2+1). The exact certificate replay checks integer identities G_i*Q_i-H=3R_i for every pattern; there are nine distinct reduced polynomials, and the largest quotient degree is seven. This is also the explicit proof architecture of the accompanying Lean candidate. Since G_i(r)=0, H(r)=0. Therefore either r=-1 or r^2=-1. For all other nonzero ratios the palette clique has size at most three. The bound is unconditional on residue field degree, split type, or ramification.

If r^2=-1, all normalized Gram entries belong to F9 inside F. All minors vanish already in that subfield, and the reduced radical quotient over F9 represents the same nonzero norm labels. The exact finite replay of all seven normalized two-label palettes and all three binary form types in F9 shows maximum three in split and rank-one type and five in anisotropic type at either square root of -1. In particular the ambient field-independent bound for this ratio is five. If r=-1, the previous nine-dimensional two-label polynomial bound gives nine (also obtainable by the F3 Gram quotient).

## Three-orbit implications

For a real configuration with three doubling orbits, at a place above 3 with exactly two distinct valuation grades the orbit-count profile is either (1,2) or (2,1). The single-orbit grade has cover factor at most three. Let r be the nonzero residue ratio of the two equal-valuation orbit representatives at the other grade. The valuation-cover argument bounds the total number of points by
- 9 if r != -1 and r^2 != -1;
- 15 if r^2=-1;
- 27 if r=-1.
The first class therefore has two rare distances whenever n>=5 by the earlier native 5--10 result. If three-orbit squared distances have two valuation grades and n>=16, the same-grade ratio must be -1. This is a genuine physical restriction, not a proof of the unrestricted root. Three distinct valuation grades still only give the general n<=27 bound.

## F27 nonzero-palette theorem

A separate exact computation over F27=F3[t]/(t^3-t-1) exhausts normalized palettes containing 1 of sizes one, two and three. There are 1+25+300=326 per form type and 978 total. The field polynomial has no roots in F3; the multiplication table independently checks every nonzero row is a permutation. All nonzero binary forms over a finite field of odd characteristic are rank one, split or anisotropic up to invertible linear transformation and scalar. Scaling a nonzero palette label to 1 preserves the rank-two split type (over a finite field each rank-two type is unique up to isometry). For rank one a realized label already has the scalar times square class, so the scaled form is a square. Translation invariance allows each maximum clique to contain zero. Exact search enumerates its possible remaining neighbors with an admissible bit-count upper bound. For every form type and every three-label palette the maximum is at most nine. The full histogram is in the receipt. One can also apply this bound over an arbitrary extension field if all normalized nonzero labels lie in F27, by constructing the Gram quotient over that subfield. It thus proves the desired two-rare conclusion for three-orbit configurations whose orbit representatives have equal valuation and normalized residues lie in F27, just as the previous F9 computation does.

Local exact scripts and immutable outputs are included. TwoLabelChar3.lean is a candidate for the actual 64 factor identities and nonexceptional Gram exclusion; the weighted cover and finite-field physical transfer remain ordinary proof, not kernel verified. No claim is made that the 11-point general proof or canonical root is solved.
