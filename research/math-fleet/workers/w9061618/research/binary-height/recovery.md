# Binary height recovery for positive prime payloads

Let `u_j=e_j−q_j` on the active coordinates. The strict inequalities in the original block predicate give `1 ≤ u_j ≤ q_j−1`. After the last active coordinate put `u_j=0`. For positive height h place bit t of h−1 at coordinate j=2^t−1. The radix there is 4q_j and the digit is u_j+2q_j bit_t(h−1). All other coordinates have radix 2q_j and digit u_j. Write P(k) for the product of the first k radices and W(h) for this word.

## Decoding

The top coordinate h−1 has zero tag. This holds even when h is a power of two, since bit_t(2^t−1)=0. The top payload is strictly positive and at most q_j−1. The lower digits occupy less than P(h−1), so P(h−1)≤W(h) and 2W(h)<P(h). If H is the larger height, the sum of the two words lies in [P(H−1),P(H)). This determines H in spite of internal carries.

Subtract the complete marker contribution for H, which depends only on H and the fixed radices. The residual now has each payload-pair sum strictly below 2q_j and at most one remaining marker bit at each marked position. It is already in mixed-radix normal form. Read the other height minus one from those bits and add the two original activity flags times q_j to each recovered payload column. This reconstructs the original pair-sum relation. Conversely, the original coordinate-sum relation determines both heights and all payload-pair sums, so the new sums coincide. The same deletion table works for the new encoding.

## Size

The exact capacity is P(k)=2^k (product of q_j for j<k) 2^m, where m is the number of powers of two at most k. For k≥1, 2^m≤2k. At stage k+1 the marker cost is at most 2(k+1). Substitution in the existing logarithmic stage count gives the polynomial loss exponent 8+c in place of 10, where c=√2−1. In the all-cutoff form the polynomial factor is [2(R+1)]^(8+c) with R=floor(sqrt(floor(log2 N))). The remaining exponential factor stays 2^(3cR+4c+3). This is an improvement for the construction at exponent c; the exponent-1/2 Erdős problem remains open.

## Checks

The exact small-prime replay checks 143,916 unordered pairs, recovers both heights, binds the old and new scalar sums in both directions, and obtains unchanged additive energy 589,752. The independent crossing test covers 4,278 boundary-height pairs through height 257, including 2,460 with genuine interior carries and 458,470 recovered payload columns. BinaryHeightMaximum.lean starts the pinned Lean verification at the maximum-height theorem. The full density upgrade awaits its own Lean check.
