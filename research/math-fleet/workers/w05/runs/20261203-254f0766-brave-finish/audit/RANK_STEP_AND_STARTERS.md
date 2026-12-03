# Rank steps and the first normalized scales

## Independent review of the rank-step lemma

In the notation of the companion RANK_STEP.md, assume the q+1 grid denominations Q,2Q,…,2^q Q exist, Q is absent from the rank-q optimum for x, and f(x+Q)≤q. Put N=x+Q. At an earliest failing positive index t, appending Q shows f(N+tQ)=q+1. For every 2^i≤t the optimum at the earlier index plus 2^i Q then has equal length and uniqueness forces that denomination. If t≥2^q, the q+1 forced entries exhaust the optimum and sum to (2^(q+1)−1)Q, strictly below N+tQ under the lower bound on x in the draft.

Otherwise 1≤t<2^q. Put j=bit_length(t), z=2^j−1−t; then 1≤j≤q and 0≤z<2^(j−1). Removing the first j forced powers leaves q+1−j entries summing to N−zQ. If z>0, add the digits of (z−1)Q, meaning the binary digits of the multiplier z−1 scaled by Q. Their number is at most j−2, since z−1<2^(j−1)−1. The new multiset pays x in at most q−1 terms. If z=0, adding 2^j Q to the optimum for x yields a second optimum for N+tQ missing Q. In either case uniqueness or minimality fails. The q=1 boundary has j=1,z=0. This checks the rank-step proof independently. In the mask corollary the preserved anchor a≥B exceeds every added power. Counting distinct powers at least Q gives 2^q Q≤B as required for a mask of size q.

## Finite exclusions valid at every binary scale

Let A=B+Qu be the first nonbinary denomination, Q its dyadic low bit, B/Q=2^s, and u>0 odd. From the independently reviewed impossibility of an entire progression of ranks ≤2, every actual high coin X≥B with one or two distinct binary powers below B added has that prescribed multiset as its unique optimum. If two actual high coins X<Y have difference expressed as two small masks P−N with at most two powers apiece, X+P and Y+N would be distinct prescribed optima of the same amount. This applies to X=B, Y=A.

The top digit can also be present in P. Suppose Y−X=B+p−n, where p is zero or a single power ≤B/4 and n is a sum of at most two distinct powers <B. Put Z=X+B. If Z is a coin, the two protected masks are Z+p and Y+n. If Z is outside S, its unique optimum is {X,B}; the rank-two step at Z forces {X,B,p} to be optimal when p>0, since 4p≤B, Z≥2B, and p is absent from {X,B}. For p=0 use {X,B} itself. When Z≠Y the two prescribed optima are distinct. In the Z outside S case they also differ whenever applicable, since Y is a different high coin from both summands if Y>X. The degenerate case p=n and Y=Z gives no exclusion and must be omitted.

The attached enumeration lists differences from both kinds of masks in normalized units. For all s=1,…,6 it excludes every one of the 1,2,4,8,16,32 positive odd gaps, respectively. This conclusion does not assume or use the externally reported four-bit theorem. For s=7 the five surviving odd integers are 73,83,85,101,107. Survival in the test establishes no existence claim. These computations cover arbitrary v where Q=2^v for the listed s; the proof uses only options available at scale Q and larger. The only non-enumerative inputs are the independently proved rank step and the order-two obstruction, both paper arguments.

The program additionally tests a conservative first-repair filter. At a tie tQ with t<B/Q and wt(u+t)=wt(t)≤3, any shorter payment needs exactly one higher coin C and binary small residual eQ+η, where e<t, 0≤η<Q and wt(e)+wt(η)≤wt(t)−1. It tests the number of low fractional bits symbolically, by reserving that many positions in a negative signed mask for C−A or C−B. Direct masks alone give all of the reported exclusions for s≤6.

## Quantitative local phase transfer

Suppose a grid point of rank at most h has an optimal representation with a fractional power p<Q and one high denomination. Keep any separate binary B as part of the fixed anchor. Fill the candidate to h+1 terms by adding the least missing aligned powers from Q,2Q,… . The resulting candidate fails by the ray bound. Delete smallest non-anchor digits until the predecessor is optimal, as in LOCAL_DESCENT.md. Let h' be the rank of that optimum, q' the smallest remaining bit of the last failed candidate, and Δ=h−h' the number of preceding deletions. A newly added bit survives because every subset of the original optimum is optimal. If q'≥Q, a fractional bit and every grid power Q,…,q'/2 were deleted; the latter powers existed before the deletion because a newly added bit ≥q' remains and the added bits filled all earlier missing slots. Hence q'≤2^(Δ−1)Q. If q'<Q it is at most Q/2. In both cases the scale 2^h Q at least halves. This controls the cost of moving from the test point to the new ray; the width of the search needed to reach that test point is a separate cost.

## Remaining scope

None of the local statements proves that a suitable test point always occurs before 2A with a summable cumulative search budget at every initial normalized scale. No proof of the full MO theorem or new kernel check of these paper lemmas is asserted.
