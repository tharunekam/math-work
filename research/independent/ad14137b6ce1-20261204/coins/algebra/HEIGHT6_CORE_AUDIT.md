# Independent height-six corridor audit

This audit checks the mathematical reduction in `height6/search_height6.py`,
the terminal budget, and the recurrence proposed on December 4. All underlying
rank-step, difference multiplicity, and lower corridor statements are inputs
from the December 3 w05 paper checkpoint. At the time of this audit usable
integer-dual rows for all dimensions 35 through 43 had not been established.
The audit alone therefore gives no new complete height-six corridor. It
includes no Lean check.

## Fractional transfer

Assume an entire height-six ray from N≥B of dyadic step Q, with
B/Q=2^s, s≥19. Inspect its first W sites strictly below 2A.
At a fractional site n fix every coin ≥B of its optimum as the anchor.
This anchor is nonempty because distinct lower powers sum to at most B−1
and a repeated lower coin would shorten to its double. Every other coin
is a distinct binary power below B. There is a fractional coin <Q.
Extend the multiset to seven terms by appending the smallest missing
aligned powers Q,2Q,... in order. Since the anchor and a fractional
coin already occupy two places, no appended power exceeds 16Q, and the
added value is at most 31Q. The resulting amount remains on the original
ray, hence its seven-term multiset fails to be optimal. Delete the
smallest nonanchor bits until the first optimum. At termination the
anchor alone would be a submultiset of the initial optimum and hence
optimal, so there is a last failed augmentation. Its optimal predecessor
contains h'≤6 coins and omits the bit p that is appended.

If p<Q then 2^(h') p≤32Q. If p=2^j Q≥Q, there must be a newly appended
bit ≥p in the failed multiset, since any submultiset of the original
optimum is optimal. Thus all j smaller aligned positions were present
in the completed multiset and were deleted, as was the fractional bit.
After also deleting p the predecessor has h'≤5−j. This again yields
2^(h')p≤32Q. Thus the dyadic chain needed by rank-step lies below B
and the predecessor's value is at least B. With Q'=p the rank-step
lemma gives an entire ray of height h' at the failed amount. Its start
lies between B and N+(W+30)Q, and its dimension s' satisfies
s'−h'≥s−5. In the unchanged-height case the new start retains all
added powers prior to any deletion, hence is at least the old start;
the proof also works with only the universal lower bound B.

Rows of lower heights 5,4,3 may therefore use respectively the rooms
at dimensions s,s−1,s−2. Heights ≤2 are already excluded by the
archived full-arithmetic-progression obstruction. At unchanged height
s increases strictly; descent is finite since Q remains a positive
integer dividing B.

## Aligned residuals and protection

There is at most one coin above B at an inspected site, since it would
be at least A and n<2A. Choose that coin when present, or a B otherwise.
The selected center has the phase of the tested site modulo Q. After
normalization every residual is a sum of at most five allowed powers
1,...,2^s, with repetitions. Carry repeated smaller powers, leaving
i distinct low bits and b copies of B with i+b≤5. Conversely every
such pair of choices is legal in the relaxed alphabet and necessarily
gives a different integer residual (quotient and remainder modulo B).
Thus its exact cardinality is Σ_(i=0)^5 (6−i) binom(s,i).

For a candidate mask of w≤5 distinct low digits, add the digits in
decreasing order. When the h-th digit u is considered, the already
protected predecessor has h coins including its single center, omits u,
and has value at least B. Requiring 2^h u≤2^s validates the dyadic
rank-step hypotheses. A failed augmentation yields a whole ray at
the new value with step uQ. For h≤2 apply the unconditional obstruction;
for h≥3 use the archived corresponding room at dimension s−log₂u.
The code pays the partial-mask value plus that room strictly inside
the stage reserve. For h≤2 it also demands partial-mask value less
than the reserve, a safe optional extra restriction.

Every opposing mask of ≤w ordinary distinct bits is a valid candidate,
even without proving its optimality. If its absolute value difference
from the protected mask were the separation of two distinct centers,
one could assign the centers to obtain the same target and a competing
representation no longer than the protected optimum. The multisets
differ because the larger center exceeds B and is absent from the
other side. Both bitmap shifts implement exactly these two possible
orientations; restricting the bits discards potential prohibitions
and remains safe.

## Dual bound and room charges

For each residual e, a center c can pay a site in [0,W) precisely when
c∈[−e,W−e). A sweep of these half-open ranges counts the number of
target sites per center. For each shifted bin of d consecutive integers,
take the maximum b_i across intersecting constant-coverage segments.
A segment strictly containing the full bin uniquely determines that
bin. Endpoint bins use the maximum over all touching segments.
This explains the separately counted interior and boundary bins in
the implementation, including the use of b−1 at open endpoints.

For t_i distinct actual centers in bin i, W≤Σ_i b_i t_i. Each within-bin
center pair has a positive distance <d. For each nonprohibited normalized
distance g the physical difference gQ can occur at most twice in S by
the archived multiplicity bound. Consequently Σ_i binom(t_i,2)≤K,
where K is twice the number of unprohibited distances from 1 to d−1.
For any integer price p>0 the maximum of
64 b_i t−p binom(t,2) over nonnegative integer t occurs at
ceil(64 b_i/p). The computed sum of these maxima plus pK divided by
64 and floored is therefore an upper bound on W. The choice of price
affects only sharpness. When K=0 all occupied bins have ≤1 center.

For stage s, charge (W+30)/2^s followed by the maximum of the mask
reserve, next stage's sufficient room, and the above lower-height
terminal rooms. This is sufficient provided the rooms are nonincreasing
at all relevant dimensions. The backward recurrence enforces that for
consecutive six-height stages. `audit_height6_core.py` checks the actual
lower tables and their joins. Beyond their finite tables the variable
fingerprint sums are decreasing by positivity of the terms in their
tails. Keeping the conservative constant rank-four and rank-three rooms
is valid there.

## Terminal fingerprint

The least signed binary weight of D=(4^11−1)/3 is 11: w(4a+1)=1+w(a)
by the archived signed-weight recurrence. A residual difference uses at
most ten signed powers. Thus sites D apart have distinct centers. Fixing
both residuals fixes a nonzero signed center difference, allowing at
most two actual ordered center pairs, and the earlier site is then fixed.
Every wholly aligned window consequently obeys W≤D+2|E|². Take one
more site than this. Its sharp fractional stage charge has numerator
D+2|E|²+31. The implementation deliberately allows a larger integer
polynomial with final constant 64 at height six (32 at height five,
where 15 would suffice).

I recomputed the infinite series independently by expanding binomial
products according to the intersection size of two subsets. In particular

    Σ_(j≥s) binom(j,k)/2^j = 2^(1−s) Σ_(i≤k) binom(s,i).

At s=44 the exact conservative fingerprint tail is
5172309953253/8796093022208. The largest terminal lower-height margin is
135943585834641/1099511627776000. Together they give
391241164995633/549755813888000, approximately 0.7116635333579925.
The companion script also independently compared four mask domains,
fifteen bin-coverage distributions, the carried residual alphabets,
and selected tails against simple direct definitions. It did not
repeat the search for finite integer-dual prices or missing gates.
