# Root review of the complete rank-eleven group

The ordinary saturation theorem in `w14_constructive/rank11/saturation.md`
passes this review. It concerns the full rational group of the weighted
Elkies–Rogers curve with parameter 13293998056584952174157235. It is not a
solution of the nine-cube problem and does not make any of the subsequent
finite point searches exhaustive over the group.

The exact quartic doubling formula on the minimal x-line gives persistent
cancellation by precisely gcd(a,d)^2. At 2 either the first coordinate is
odd or the second is odd; at every odd bad prime, including 3, the two
valuations are at least three and exactly two when the numerator is
divisible by that prime. At other primes common vanishing would force
9d^2=0. The displayed real escape bounds therefore give the claimed
canonical height lower bound after summing the geometric series.

The torsion-translation argument also works at 3. When v(X)>0, the two
factors Y-4d and Y+4d have minimum valuation one and their product is X^3.
The translated abscissas consequently have valuations 2-2v(X) and v(X).
When v(X)<=0, both translated abscissas have valuation 1-v(X)/2>0.
Exactly one of the three torsion translates avoids each bad numerator
factor. Averaging their equal heights gives a lower bound exceeding 11
for every nonzero vector in the free lattice.

The independent audit computes its Gram intervals from four exact integer
doublings and exact chord additions, without the producer's rounded Gram.
Its covolume bound 666179 and packing argument imply an index at most 1707;
the producer's weaker bound 2080 is sufficient as well. The square root in
the packing radius and the linear relationship between subgroup index and
covolume are both essential and are correctly used. The independent
finite-field audit checks all 3421 character rows at the 311 non-three
prime indices through 2080, and an independent rank-twelve character test
including the torsion direction excludes index three. Thus no possible
prime divisor of the full index remains.

The rank upper bound is the stated unconditional 3-isogeny descent bound,
and rank eleven is independently witnessed modulo five. The rational
torsion is exactly three by the two good reductions and the absence of a
rational two-torsion point. Together these arguments certify the full
rational basis. The 81 kernel cosets are a valid new construction domain;
they do not constitute a proof that a ninth cube exists.

Reproducibility: `w14_cubic_trace/after10/rank11_audit/SHA256SUMS`
binds the independent exact script, log, and detailed review. These are
ordinary mathematical and computational certificates, not Lean checker
receipts.
