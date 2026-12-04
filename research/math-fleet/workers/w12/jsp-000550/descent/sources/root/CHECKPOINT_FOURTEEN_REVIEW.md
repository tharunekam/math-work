# Checkpoint fourteen: complete matching pairing and the next conic

**The original JSP-000550 / Erdos677 problem remains open.** This
checkpoint completes an exact coefficient-two pairing computation and
records its zero value, with the precise limits of that result. It also
saves the next coefficient-six norm reduction and all-length projected
LCM theorems. No complete original submission, acceptance, award or
original-solution upstream merge is claimed.

## Coefficient two: the pairing is zero

All three original matching conics now have checked points, producing
compatible quartics. The exact Fisher cubic invariants, their product
square root and the quadratic used in the local formula are explicitly
reconstructed. The full Hilbert product is+1, or0 in Q/Z.

The good finite places contribute-1 through one120-digit cyclic
residue ring. All22 exceptional finite places contribute+1 in total;
the three real places contribute-1. The root independently replayed
the complete calculation, checked the cyclic integer reduction and
Jacobi symbol in Python, certified all real signs with rational Sturm
intervals, and checked the dyadic squareclass dimensions. At the hard
dyadic place,13 explicit independent norms fill the norm hyperplane
in the14-dimensional squareclass group and reproduce the negative
Hilbert symbol without calling that symbol routine.

The entire seven-dimensional matching subspace is therefore isotropic.
Its five known global control classes pair trivially, and the two
remaining quotient generators have the checked zero pairing. This is
not an unrestricted Selmer computation, a full rank bound, a rank-seven
claim or a global point on any missing quartic. Unknown nonmatching
classes may still pair against these classes. The team continues with
missing-point searches and a distinct degree36/global-Selmer attack.
[Independent proof review](sources/root/FISHER_PAIRING_REVIEW.md).

## Coefficient six: an exact soluble conic, coordinates outstanding

The sum class308 is reduced exactly to X^2-A*Y^2=B over the degree15
field, with norms-2 and14177639161936963496220633. Its global Hilbert
test proves existence of a point. Actual coordinates remain outstanding.
Two available quartics have checked compatible invariants and Hessians.
The eventual local pairing reduces to the character of one content
ideal and four exceptional47-adic corrections, once the missing
quartic and quadratic are constructed. The full root replay passed.
A separate end-to-end replay on the same first quartic, with zero as
the second Selmer argument, returned the required sign+1. Its cubic
square root, content ideal and all four local corrections were checked
exactly. This verifies the method on a known answer; it does not compute
the intended pairing with h40.
[Review and precise remaining gap](sources/root/SECOND_SIX_REDUCTION_REVIEW.md).

## All lengths: the projected LCMs must have large unequal parts

The LCMs of the two longer blocks centered at m-n and m+n+k+1 share
the common original LCM. Exact polynomial crossing identities bound
their additional common part by a coefficient-only integer and at
most floor((k+1)/2) explicitly classified exceptional linear factors.
Under one-way original divisibility, k>=5 and
log m>120k^2*log(3k), each projected LCM divided by their gcd exceeds
m^(k/10), with more than k/11 distinct excess prime bases on each side.
The original equality does not propagate to projected divisibility.

A stronger primitive-degree addendum treats the two neighboring
differences and the reflected resonance explicitly. An exact CRT
control has the full25-cell grid and correct periodic defect ratio6
but different true original LCMs. This demonstrates the remaining
need for the exact integer product equation. These are necessary
conditions, not an original contradiction.
[Independent review](sources/root/PROJECTED_LCMS_REVIEW.md).

## Verification and continuation

Seven new root replay receipts cover the third original quartic, exact
global Fisher data, complete local pairing, separate Jacobi audit,
projected-LCM controls, coefficient-six second reduction and its known-zero
pairing control. Each
returned zero with empty stderr and exact frozen-output agreement.
The supplementary odd-group sign formula has a complete proof and
separate cycle, inversion and residue-character controls. The actual
Magma norm timeout is retained with exact input and output hashes.

The complete length-five coefficient cases4/3 and3 and root exclusions
coefficient2/class4 and coefficient6/class40 are unchanged. All28
previously kernel-checked Lean research sources remain preserved. The
new number-field and analytic work is not end-to-end Lean. Five full
length-five ratios and arbitrary lengths remain unresolved. The lane
remains w12 under issue59; its three workers have distinct subproblems
within the same original target.
