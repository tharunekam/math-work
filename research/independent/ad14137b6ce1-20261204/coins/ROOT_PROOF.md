# MO 489584: complete paper argument and formalization boundary

This document assembles the argument for the original coin-system theorem,
using the exact finite certificates and separately audited arguments in this
directory. The paper argument now reaches the registered conclusion. Its Lean
translation is incomplete: there is no checked Lean root, official root-checker
verdict, root submission, or observed upstream landing from this run.

The original question is <https://mathoverflow.net/questions/489584>. The exact
target is `OMA.S_mo_489584.main` in `OMAStatements.S_mo_489584`. A fresh upstream
main fetch matched statement blob `a8ebae40168d79b9e4967653916a8150b6326c22`;
see `verifier/live-statement-binding.json`. This is a continuation of the
credited w05 work identified in `README.md`, not a new-from-zero attempt.

## 1. Statement and reduction to a first extra denomination

Let S be a set of positive integers. Assume:

1. For each a in S there is b in S with a < b ≤ 2a.
2. For every D there is a in S such that every larger c in S satisfies a+D<c.
3. Every positive integer has exactly one shortest multiset representation by
   elements of S.

We prove that S is the set of all powers of two. Write R(n) for its unique
shortest multiset and f(n) for the cardinality of R(n). Put R(0)=∅. Every
submultiset of a shortest payment is shortest for its own total: replacing it
by a shorter payment would shorten the original payment. Uniqueness then
identifies it with the chosen R at that total.

A payment for 1 and positivity force 1∈S. If every denomination is a power
of two, assumption 1 at 2^i forces 2^(i+1)∈S. Thus it is enough to rule out a
nonpower denomination. Suppose there is one, and take the least such A. Let
B=2^k be the power of two with B<A<2B. Applying assumption 1 inductively below
A shows that every power through B is in S. By the choice of A, these are
exactly the denominations below A. This description is used only at payment
totals below 2A; the rays constructed later are full infinite rays.

## 2. A global two-coin obstruction

### 2.1 Every positive difference has multiplicity at most two

If two distinct two-coin payments have the same positive total T, then T is
a denomination. A shortest payment has at most two coins. It cannot have
zero coins, and two coins would contradict uniqueness, so it has one.

Suppose a positive difference d occurs at three lower endpoints a<b<c: all
of a,a+d,b,b+d,c,c+d belong to S. The two-coin ties first give a+b+d and
a+c+d in S. Two further ties give both c+(a+b+d) and c+(a+b+d)+d in S.
The compared multisets really differ, since a>0 and the larger constructed
coin exceeds the competing endpoint. Keeping a,b fixed and iterating gives
the full denomination progression c+t(a+b+d). Such a progression supplies
a coin above every integer x and at distance at most c+a+b+d. It contradicts
assumption 2. Therefore every positive difference between denominations has
at most two lower endpoints.

### 2.2 No positive-step ray has shortest length at most two

Here is a finite, integral counting proof. Let M(X)=|S∩[0,X)|. The difference
bound implies that a finite set of denominations below a² has at most 3a
elements for a≥1. It also bounds the total number of ordered pairs lying in
the same one of any disjoint bins of length L by 4L.

Suppose M((Cz)²)≥z for every positive z and some positive integer C. Set
K=8C, N=4K²+1, Z=3K³K^N+1, and L=Z². For i=0,...,N−1 put b=K^i and consider
the consecutive L-bins with indices from b² through (Kb)²−1. The counting
lower bound at their right endpoint and upper bound at their left endpoint
show that this block contains at least 5bZ denominations. Let M_i be its
actual count and E_i its ordered intrabin pair count. Then

    2bZ ≤ M_i ≤ 3KbZ,
    M_i² ≤ (Kb)²(M_i+E_i).

The definition of Z gives K²M_i≤Z². Cancelling b² in the second inequality
therefore yields L≤K²E_i. The N blocks are disjoint, whereas their combined
pair budget is at most 4L. This would imply NL≤4K²L, contradicting N=4K²+1.

If every total c+tq, q>0, had a payment of at most two coins, take C=c+4q+2.
For each z≥1 the first (z+1)² of these distinct totals lie below (Cz)². They
are sums of two members of {0}∪(S∩[0,(Cz)²)), allowing zero to pad a short
payment. Consequently (z+1)²≤(M((Cz)²)+1)², giving the impossible lower
bound just considered. An eventual ray reduces to a full ray by shifting c.

All of this section is now Lean checked, with standard axioms only, in
`verifier/rank-two/`. The four modules and their receipts are described in
`verifier/rank-two/ORDER_TWO.md`. The final wrapper uses the registered
positivity, unique-shortest-payment and gap hypotheses. It does not use the
root theorem or the successor-ratio hypothesis.

## 3. From a failed augmentation to an infinite ray

The checked rank-step lemma has the following form. Suppose R(x) has q≥1
coins, omits p, the denominations p,2p,...,2^q p are available, 2^q p≤x,
and f(x+p)≤q. Then

    f(x+p+tp) ≤ q  for every integer t≥0.

The proof uses the first putative failure along the ray. Appending each
available power to an earlier optimum forces that power into the failing
optimum by uniqueness. For a sufficiently large failure index, the q+1
forced powers fill its cardinality but sum to too little. At a smaller
index, the binary complement gives a shorter payment for x or a distinct
equal-length payment missing the forced smallest digit. The cases are
detailed in `archive/resume-basis/HEIGHT_THREE_CORRIDOR.md` and
the archived rank-step source. The compiled common source is
`verifier/ProtectedCoinMasks.lean`.

If a distinct digit p is appended to a shortest q-coin payment and the result
is not shortest, its true optimum has at most q coins. Indeed an optimum of
q+1 coins would have to equal the candidate by uniqueness. Thus a first
failed augmentation satisfying the power-chain conditions gives a full ray.

The checked `failed_descending_mask_ray` in
`verifier/mask-transfer/FailedMaskTransfer.lean` performs this extraction for
a descending distinct mask with explicit exponent/rank bounds. It assumes
no exclusion of rays. The full quantitative transfer used next is now also
checked in `verifier/mask-transfer/FractionalCoinTransfer.lean`, including
the least-missing-digit construction and the original optimum's anchor.

## 4. Fractional digits force a controlled new ray

Let Q be a power of two dividing B, write B/Q=2^s, and suppose a full ray
starting at N≥B satisfies f(N+tQ)≤h. We consider its sites below 2A, with
sufficient dimension s≥h. Call a power in R(n) fractional if it is below Q.

At a fractional site n, retain as an anchor U every coin of R(n) at least B.
There is at most one coin at least A, because n<2A. Every other coin is a
binary power below B, and such smaller coins cannot repeat: two equal ones
could be replaced by their available double, shortening the payment. The
remaining coins therefore form a set E of powers below B. The anchor is
nonempty, since distinct powers below B total at most B−1 while n≥B. Its
total is at least B, its cardinality b is positive, and it is shortest by the
submultiset observation. A fractional digit belongs to E.

Adjoin the least missing aligned powers from Q,2Q,4Q,... until the candidate
has exactly h+1 coins. Call the nonempty added set F. If r=|E|, we add
h+1−b−r powers. At most r−1 existing residual powers are aligned, because
one is fractional. Thus the largest new aligned exponent is at most
h−b−1≤h−2, and

    sum F ≤ (2^(h−1)−1)Q.

In particular every new coin exists and is below B. The augmented total
n+sum F lies on the old ray, so the h+1-coin candidate is not shortest.

Add the distinct digits of E∪F in decreasing order to U, and stop at the
first failed augmentation. Write p for its last added digit, q for the
predecessor cardinality, and n′ for the failed candidate's total. Then q≤h.
At least one digit of F survives in that failed candidate: otherwise it
would be a submultiset of R(n), hence shortest. Every deleted original
digit is smaller than p, and their distinct sum is less than p. A surviving
added digit is at least p. Therefore n′≥n; also n′≤n+sum F.

Let Δ=h−q be the number of digits omitted from the full augmented candidate.
If p<Q then p≤Q/2, so 2^q p≤2^(h−1)Q. If p≥Q, every aligned power between
Q and p/2 is present in E∪F and has been omitted, since F fills the least
gaps and some F at least p survives. At least one fractional digit has also
been omitted. Therefore

    1+log₂(p/Q) ≤ Δ,
    2^q p ≤ 2^(h−1)Q ≤ B.

All required powers through 2^q p are denominations. The predecessor's total
is at least B, so the rank-step lemma gives a full rank-at-most-q ray at n′
with step p. Put j=log₂(B/p). In both cases

    q≤h,    j−q≥s−h+1.

If the fractional witness is among W tested sites beginning at N, we obtain

    B≤n′≤N+(W+2^(h−1)−2)Q.

The case q≤2 is impossible by Section 2. At equal height q=h, the dimension
strictly increases. These conclusions include anchors with several copies
of B and rays of arbitrary phase modulo Q.

The accepted Lean theorem `IndependentCoins489584.Corridor.fractional_ray_transfer`
states this directly in dyadic exponents. With Q=2^r, it produces a start N′,
step 2^p and rank q satisfying n≤N′, N′+2^r≤n+2^(r+h−1), 1≤q≤h and
p+q+1≤r+h, together with the entire new ray. All twelve printed auxiliary
and final axiom reports in its receipt are standard. It assumes only the
displayed binary-prefix, optimum and original-ray conditions; no low-ray
obstruction or conclusion of the root is assumed.

## 5. Aligned windows and their finite covering certificates

If all W tested sites lack a fractional digit, choose an actual center C≥B
from each optimum: its nonbinary coin when present, or one copy of B otherwise.
All selected centers have the phase of N modulo Q. The remaining at most
m=h−1 coins are aligned binary powers at most B, with repetitions allowed.
After carrying below B, the normalized residual alphabet is

    E(s,m) = {b·2^s+x : b≥0, 0≤x<2^s, b+popcount(x)≤m}.

It has M=Σ_{i=0}^m V(s,i) elements, where V(s,i) counts s-bit words of weight
at most i. Thus the aligned sites would be covered by translates of this
finite alphabet centered at actual denominations.

Certain center differences are impossible. A signed representation of a
positive difference gives two different payments at the same amount. It
suffices to know that the longer or tied payment is shortest; its distinct
competitor has no more coins. Protecting its descending prefixes uses only
smaller-height corridors and the rank-step lemma. There is no need to protect
both sides simultaneously. The checked separated-mask theorem constructs a
longer or tied side with nonadjacent exponents, giving the stronger prefix
dimension bounds used by the finite gates.

Partition center coordinates into bins. Let b_i bound the number of sites
one center in bin i can cover, and k_i be its number of actual centers.
Let b be an upper bound on the number of allowed positive differences shorter
than a bin. Section 2 bounds the total unordered intrabin pair count by 2b.
For any positive integer price p and denominator d, one exact coverage bound
is

    d·coverage ≤ 2pb + Σ_i max_{k≥0}(d b_i k − p k(k−1)/2).

The maximizer may be chosen as ceil(d b_i/p). A second bound, with
S₁=Σb_i and S₂=Σb_i², is

    coverage ≤ S₁ + sqrt(4bS₂).

The latter follows from k≤1+sqrt(k(k−1)) and finite Cauchy–Schwarz; its
Lean form uses a squared integer inequality. The general quadratic-price
and squared-Cauchy lemmas are now checked in
`verifier/bin-certificates/FiniteBinOccupancy.lean`.

There are several independently certified choices for the forbidden
differences and bin weights. The small dimensions use exhaustive finite
covering searches or exact bin duals. Larger dimensions use a separated
signed-mask count, an all-width guarded signed-mask bridge, or a sparse
fingerprint. A gate always proves that fewer than W sites can be covered;
Section 4 then supplies the next ray. The finite choices are proof witnesses,
not estimates from random sampling.

### Exact signed-digit counts

For an integer y and an integer budget m≥2, let R_bal(y) be the minimum of
max(P,N) over signed binary representations with P positive and N negative
digits. For a real price θ∈[0,1], let f_θ(y) be the minimum scalar cost
θP+(1−θ)N. The exact threshold theorem is

    R_bal(y)>m  if and only if  max_θ f_θ(y)>m.

The equality case is substantial. Feasible binary carry paths are closed
under pointwise minimum and maximum. At a rational exposed price a/d,
two extremal optimal paths differ on neutral intervals. Feasible prefix
and suffix switches confine partial profits to an interval of length one.
Every d steps they return to zero. The interval therefore splits into
primitive blocks, each changing (P,N) by (−(d−a),a). The precedence relation
between these blocks is an oriented path. Initial segments of a topological
order realize every intervening lattice point on the exposed edge. This
closes the integer minimax equality case; see
`algebra/EXACT_BALANCED_DUAL.md` and its independent audit for all boundary
cases and the exact formulas.

An exceptional word has one upward crossing of its scalar-cost graph at
level m. At a crossing, θ=(m−N)/(P−N), the denominator is at most the word
width plus one, and the right derivative is positive. The finite counter
sums these disjoint events at every possible reduced rational price. Its
lexicographic cost selects the right derivative. All counts are integers.
The original 128-bit counter, the checked multi-limb extension, their exact
reproduction commands, source hashes and independent comparisons are saved
alongside the chosen tables. The finite gates use only their recorded
budget/width domains. Machine-word limits are not silently extrapolated.

The full exact threshold, including the equality case, is now checked as
`CoinSignedDual.exact_balanced_threshold` in `CoinSignedBalancedCore.lean`.
Its Lean equality proof uses a finite price-recurrence invariant: attainable
optimal slopes fill a complete residue-class interval, and every tied union
preserves that interval. See `verifier/exact-dual/FINITE_DP_INTERPOLATION.md`.
This is a separate route from the paper's neutral-block interpolation above.
The subsequent finite crossing-count semantics, evaluated integer counts and
larger pressure bounds remain distinct formal obligations.

## 6. The all-height corridor, with total room strictly below B

Each successful gate pays for its test window, any mask allowance used to
forbid differences, and the fractional transfer. Heights never increase.
If height stays fixed, dimension increases. Therefore a dependency path
charges each pair (h,s) at most once, even if it skips intermediate heights.
It cannot continue forever at fixed B because every new dyadic step is a
positive integer dividing B. All starts remain at least B. A strict bound
on cumulative travel keeps every tested payment below 2A.

The audited sparse cone excludes every ray with 64h≤7s when the unused room
is at least 3B/64. Its fingerprint has signed weight 2(h−1)+1 and cannot be
a difference of two allowed residuals. Counting the fixed positive center
difference bounds an aligned window by the fingerprint plus twice the square
of the residual count. The finite sum and binomial tail are in
`archive/resume-basis/SHARP_SPARSE_CONE.md` and its preserved checker.

The remaining dimensions are covered by these exact ranges:

| Heights | Exact finite evidence | Largest relevant room or total charge |
|---|---|---|
| 3–6 | Archived small gates and audited lower-tail improvements | Special guards listed below, each below B |
| 7–9 | Independently replayed 42, 49 and 55 stage ledgers | Γ₉(28)=8520460270559/8796093022208 |
| 10–15 | 457 independently replayed gates | Every initial room below 0.95B |
| 16–79 | 18,638 independently replayed exact gates | No larger than the height-nine maximum at s≥3h+1 |
| 80–327 | 309,876 independently replayed gates | Total slab charge 0.0437585766921984... B |
| At least 328 | Analytic endpoint moments and transient pressure bound | Total tail charge 0.017758405057458546... B |

All displayed decimals are explanatory. The certificates make the decisive
comparisons as integers or exact rational numbers.

The finite pressure slab uses W=2^w, D=2^l, c=s−w and R=W/D. If
d=floor((w−m+1)/m)≥2, termwise binomial ratios imply

    S₁≤2RM,
    S₂≤2R V(w,m)² (1+d^(−2))^c/(1−d^(−2)).

The strict squared-Cauchy gate is

    D>2M,
    R(D−2M)² > 8b V(w,m)² (1+d^(−2))^c/(1−d^(−2)).

Its exact arithmetic, allowed-difference inputs, source hashes and every
recorded stage are independently replayed in
`joins/FINITE_PRESSURE_SLAB_AUDIT.md`. The infinite tail uses a weighted
version of these endpoint moments with t=10/61 and a rigorously rounded
1024-step pressure transient. The transient coefficient is below 24 and is
used only at widths at least 1024; the height-328 guards imply that domain.
See `weighted-tail/TRANSIENT_STARTUP.md` and its independent audit.

One must account for the dimension at which a path exits the slab. At its
first height h≥80, the three possible exits to q<80 have dimension at least

    160+q+2          for a fractional refinement,
    80+2q           for a separated-mask prefix,
    14+T(q)         for a guarded bridge prefix.

Here T is the explicitly recorded bridge guard and the actual slab's minimum
window loss is 12. All three bounds are at least 3q+1. For q≤15 we use the
already proved room at the restricted entrance dimension. For 16≤q≤79,
the room at 3q+1 is enough. An actual larger dimension can be reduced to a
certified one by taking a dyadic subray at the same start.

The resulting maximum slab-exit reserve is Γ₇₉(238), about 0.9238762401.
Adding the entire slab charge gives about 0.9676348168, below the direct
explicit-base maximum Γ₉(28)≈0.9686641840925176. A high-height path entering
the base directly uses this latter maximum; one visiting the slab uses the
smaller slab-plus-exit bound. Adding the infinite tail consequently gives

    r = Γ₉(28) + (exact higher-height charge)
      = 0.9864225891499762... < 0.987 < 1.

The full exact fraction is in `joins/corridor-stitch-H80.json`. It is bound
by SHA-256
`cee5478e54b08ef0c5ff7d9cc453fbf6ce22fd6fb3a68015041dd2530154ba84`.
The independent final audit replayed the middle choices and stitch
byte-for-byte and checked the exit logic, strict rational comparison and
root reduction; see `joins/FINAL_CORRIDOR_AUDIT.md`.

We have therefore established the paper corridor statement: a full
rank-at-most-h dyadic ray of step p, dimension j=log₂(B/p), and start N≥B
is impossible if 2A−N>rB and j≥3h+1. The following additional small guards
are also available, each with room strictly below B:

| h | Required dimension j | Sufficient normalized room |
|---|---|---|
| 1 or 2 | No dimension needed for the global obstruction | 0 |
| 3 | 7 | 16972601263143/35184372088832 |
| 4 | 8 | 1307089/1310720 |
| 5 | 15 | 29507037/32768000 |
| 6 | 19 | 2310299/2621440 |

The height-four, dimension-eight room is about 0.99723. It is below one but
does not belong to the common 0.987 family; conflating those two statements
would be incorrect.

## 7. A guarded signed comparison rules out the first departure

Factor A−B=uQ with u positive odd and Q a power of two. Let L be the bit
length of u and U=2^L. Since uQ<B and B/Q is a power of two, UQ≤B.

The original one-sided finite-state certificate constructs disjoint signed
masks P,N with

    P−N=u,    N<U/2≤u,    P<3U/2.

It also designates one side of

    A+NQ = B+PQ = T

whose payment has at least as many coins as the other. Every descending
augmentation of the designated side satisfies precisely the corridor
guards above: rank q=3,4,5,6 at dimensions at least 7,8,15,19, respectively,
and rank q≥7 at dimension at least 3q+1. Ranks one and two only require
the rank-step power-chain guard j≥q.

For clarity, this root step uses the original slope-three bridge in
`algebra/ONE_SIDED_BRIDGE.md`. The optional slope-15/4 bridge is a separate
center-difference input used by some finite gates.

### Why the finite-state certificate covers every word length

Read the input bits from high to low. For bit b, higher carry c and chosen
lower carry c′ in {0,1}, the signed digit is b+c′−2c when it belongs to
{−1,0,1}. The terminal lower carry is zero. The leading one allows only a
positive leading digit with zero higher carry, or a zero leading digit
with higher carry one. Thus the negative mask has no leading-half bit,
which enforces N<U/2.

For a fixed protected sign, a state records carry, a lower bound on spare
prefix capacity, and a lower bound on the protected-minus-competing length.
Spare is clipped above at 4, and score above at 7; states with negative spare
or score below −7 are discarded. Clipping only weakens a lower bound. Each
retained state still has an actual signed-digit history and satisfies every
guard tested so far. A final score at least zero certifies the required
length comparison. Downward closure records weaker valid bounds. For the
universal word test, retaining inclusion-minimal reachable profiles suffices
because a larger profile can simulate every continuation of a smaller one.

Past depth 22, prefix capacities have periodic increments of period three.
The exact antichain collections repeat at equal phases: depths 71 and 74
for a double positive anchor, and 68 and 71 for the single-2B anchor.
Their maximum sizes are 141 and 176. Every odd terminal-word test in the
preperiod and period passes. Equality of the collections at equal phases
then gives all later lengths by induction. An independently implemented
replay agrees. Lean has now checked the path/profile semantics, the generic
induction, and both concrete recurrent books. The kernel certificate uses
a smaller invariant obtained by pooling equal-phase layers after depth 16:
729 double-anchor rows and 1,047 single-2B rows. Its finite transitions are
kernel checked. The final natural-number and descending-mask interfaces are
also accepted: `IndependentCoins489584.OneSided.signed_masks_exist` returns
the full `SignedMasks` witness for every odd natural input and either anchor
mode, with the value, length, ordering, room and prefix-guard conditions.

### Anchors and available room

The negative payment starts with the denomination A. Without a terminal
positive carry, the positive payment starts with B. With a terminal carry
and UQ<B, it starts with {B,UQ}. That pair is shortest: if its total were a
coin, adjoining UQ to the optimum {B}, with 2UQ≤B, would give a forbidden
rank-one ray. Otherwise a two-coin payment is shortest and unique. In this
case use the double-anchor automaton regardless of whether 2B is a coin.

If UQ=B and 2B is a denomination, use its one-coin anchor. If it is not,
{B,B} is shortest and is the double anchor. The certificate accounts for
that extra coin in all subsequent ranks and length comparisons. Every
ordinary remaining digit is below B and absent from the anchor. Every
tested physical dimension is at least its certified dimension relative
to U. Each predecessor total is at least B.

The two complete payments are distinct: A occurs only on the negative side,
whereas the positive side uses B, possibly 2B, and smaller binary powers.
Furthermore

    T=A+NQ < A+uQ = 2A−B.

Every prefix starts at least at B and ends at most at T, leaving strictly
more than B before 2A. If the designated payment stayed shortest through
all augmentations, its distinct competitor of no greater length would
contradict minimality or uniqueness. Otherwise its first failed augmentation
produces a ray with one of the certified guards. Section 2 or Section 6
excludes that ray, because all its required rooms are strictly below B.
Both cases are impossible. Thus the first nonbinary denomination A does
not exist. Section 1 gives S={2^k:k∈ℕ}, the registered conclusion.

## 8. What remains before an accepted root submission

The assembled paper proof depends on mathematical arguments plus exact
computational certificates. Supporting module receipts establish only their
named Lean results. The original first-departure and odd-scale reductions,
actual aligned-center decomposition, full signed-cost threshold, and
all-word signed-mask interface are now checked. Remaining formal work
includes evaluated finite covering/counting certificates, pressure bounds,
physical signed-center admissibility and the infinite-tail estimates.
Finite crossing-count semantics are now checked. The signed masks are fully
bound to genuine shortest payments in the accepted conditional classification;
the general lexicographic corridor induction and weighted endpoint moments
are also accepted. The concrete room function and budget-preserving gates
must still instantiate that assembly. The checked pieces are listed in
`verifier/FORMAL_DEPENDENCIES.md`.

No axiom asserting the desired theorem, corridor, finite count or universal
mask witness is an acceptable substitute for those steps. No `sorry` or
untrusted native computation may appear in the accepted root's dependency
report. Once the complete source exists, it must pass the unmodified
official checker against a fresh exact upstream statement and prerequisite,
then follow the publisher contract with a clean upstream-based submission.
An immutable research commit is progress preservation; completion is recorded
only after the proof actually lands upstream.
