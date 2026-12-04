# Checkpoint nine: all-length restrictions and the coefficient-twelve global gap

This checkpoint concerns JSP-000550 / Erdős 677 on the existing w12 claim.
The original conjecture is still open. No complete Justin submission, acceptance,
award, or upstream solution merge is recorded. The previously complete length-five
coefficient cases 4/3 and 3 are retained unchanged. The results below are partial
restrictions, not a reduction of arbitrary lengths to length five.

## All lengths: two written theorems and an exact Lean obstruction

Put M(t,k)=lcm(t+1,...,t+k). The new proofs apply even under the weaker assumption
M(m,k) divides M(n,k), where k>0 and n+k<=m.

For every fixed eta>0, all sufficiently large later starts m satisfy
k<m^(11/24+eta). The threshold depends on eta and is not made effective here.
The proof first bounds the number N(Y) of later terms with a prime-power divisor
larger than Y by

    N(Y) << log m + k/log m + k^2/Y + mk/Y^2.

Each large prime power has an earlier owner. The reduced ratio of its later term
to its earlier term has numerator at least a constant times log m; the possible
ratios occupy an interval of width O(k/m). Farey spacing and the number of
multiples of each numerator give this upper bound. Classical prime counting
first yields k=O(sqrt(m)/log m). The four-term exponential-sum estimate in
Liu, Wu and Yang's Proposition 4.1 then applies with Y=sqrt(m)log m and forces
N(Y)>=0.4k when k>=m^(11/24+eta), contradicting the upper bound.

The primary reviewer opened the authors' manuscript at Proposition 4.1 and its
explicit specialization before Section 5, checked the zero shift and the full
range 1<=D<=x^(2/3), and independently recomputed the four dyadic exponents
11/24, 5/12, 4/9, 17/40. The restricted shorter statement (4.3) is not used
outside its range. The lower dyads are bounded trivially below m^(9/20).
The argument counts prime powers throughout, so it does not silently substitute
distinct primes for the available weighted logarithmic contribution.

Separately, if E(T) counts later starts m<=T admitting any such interval pair,
then E(T)=O(T/(log T)^(1/100)). Small lengths are counted using the finite list of
normalized product ratios and the strict dependence on scale at a fixed direction.
For the other lengths, large prime sites must share one ratio whose numerator
exceeds the short prefix length. Matomäki and Radziwiłł's quantitative theorem
then bounds the exceptional prefixes. The primary reviewer checked their stated
uniformity in the multiplicative function, the dyadic mean, the constant
delta=51/200, and the summation over lengths and dyadic intervals. This counts
later starts, not the number of pairs. It allows sparse exceptions.

The exact lemma TwoPrimePowerObstruction.lean proves that two transported prime
powers whose product exceeds the cross-determinant bound and whose later
cofactors are coprime rule out one-way divisibility. Its producer receipt and
clean-source replay have exit zero and only propext, Classical.choice and
Quot.sound. The primary reviewer read the proof and independently reproduced
the finite controls: 2,088,072 owner-pair checks, including 1,418 over-threshold
pairs. Root replay receipts distinguish a successful kernel run from a busy
shared runtime; an exit 75 is never counted as a check.
The primary agent's additional clean kernel replay encountered that busy lock
on every scheduled attempt and did not obtain a proof verdict. The successful
clean worker replay is the kernel evidence for the new source in this checkpoint.

The strongest all-length result is in
[OWNER_COUNT.md](sources/search2/original-gap-audit/OWNER_COUNT.md).
The density argument is in
[EXCEPTIONAL_STARTS.md](sources/search2/original-gap-audit/EXCEPTIONAL_STARTS.md).
The earlier structured-cofactor argument is retained as a separate weaker
restriction. Published inputs and prior related work are cited in the packet;
no priority claim is made.

## Coefficient twelve: local solubility is certified, global solubility is unknown

The class-117 quartic over the degree-fifteen pair field is everywhere locally
soluble. Its explicit nonzero 2-Selmer class is the untwisted Kummer class of
the difference of the two infinities. It comes from a global point precisely
when the corresponding global norm equation has a solution. The root replay
reproduced the complete local certificate and the norm identities, including
the dyadic unit tests and the places outside the finite bad set.

The branch splitting field supplies only the line through that known class.
The full 2-saturation of the four constructed untwisted elliptic points supplies
four independent Kummer classes; the two dyadic conditions and the prime over
13 leave only the same line in the target Selmer group. A fifth independent
class, obtained by halving a sum on the pointed class-29 curve, fails at two
degree-four places above 11. The complete projective-chart valuations there
are odd (1,3,1). Thus the five-dimensional span actually constructed still
contributes only the known line. This does not compute the complete Selmer group.

Three quaternion classes from the untwisted points and one from the pointed
class-29 half have neutral total Hilbert symbols on the allowable common rational
directions. The root replays reproduce all these exact outputs. A new globally
defined class with the required local Kummer conditions and nonzero
Cassels–Tate pairing could give an obstruction; no such class is supplied here.
The primary reviewer checked the number-field formula in Fisher's Theorem 3.1.

See [ANCHORLESS_SELMER.md](sources/c/ratio12/ANCHORLESS_SELMER.md),
[PAIRING_PARTNERS.md](sources/c/ratio12/PAIRING_PARTNERS.md), and
[POINTED_PARTNER.md](sources/c/ratio12/partner29/POINTED_PARTNER.md).
The remaining coefficient-twelve task is global, not a missing low-modulus test.

## Reproduction and continued ownership

The frozen producer manifests, actual root replays, source files, and exact
stdout are included. PARI exited zero with empty stderr; outputs were compared
byte for byte. The source-only archive follows the earlier six archives.
The checkpoint-eight publication receipt records the previous commit, all 315
changed blob checks, and ten exact file readbacks.

The coefficient-two twist-four candidate is under separate independent review;
this checkpoint does not certify its newly proposed exclusion. The other
coefficient-two twist and the remaining coefficient ratios are open. Research
continues within the same original claim, with disjoint internal assignments.
