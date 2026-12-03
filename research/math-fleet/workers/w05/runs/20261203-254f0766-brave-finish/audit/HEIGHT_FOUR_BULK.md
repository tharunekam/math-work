# Rank-four covering windows from normalized dimension 28

These are auxiliary paper and integer-computation results. Assume the rank step, the order-two obstruction, the positive-difference multiplicity bound two, and the rank-three travel bounds in THREE_DIGIT_CATALOG.md. Let B=2^k, let A be the first nonbinary coin, and let a rank-at-most-four whole ray start at N≥B with dyadic step Q and s=log₂(B/Q)≥28.

If N≤2A−0.46B then this ray is impossible. The stricter test corridor ending at 2A−0.7B in the companion rank-four work also satisfies the requirements here. These high-dimension gates alone do not produce a rank-four or lower ray from every first departure.

## Fractional transfer

Below 2A, retain the high anchor of an optimum, with its copies of B as necessary, and append the least missing aligned powers until the candidate has length five. When a fractional power occurs among its other digits, the sum of newly appended powers is at most 7Q. Indeed at most three additional powers are needed, the sole case of three uses Q,2Q,4Q, and with fewer additions at most two original aligned digits occupy earlier slots. With two additions and one previously occupied aligned slot, the largest possible sum is 2Q+4Q. With one addition it is at most 4Q. Deleting least digits until the last failed augmentation yields a height h'≤4 and step Q' with 2^{h'}Q'≤8Q by the scale inequality in LOCAL_DESCENT.md. For h'≤2 this is already a contradiction. With h'=3, Q'≤Q and the rank-three travel needed is at most G(28)B=(110557/33554432)B. With h'=4, the new step is at most Q/2, there were no earlier deletions, and the new start is between the current site and that site plus 7Q. An impossible window of W sites therefore costs at most (W+6)Q.

## The fixed shift

For a wholly aligned interval of ranks at most four, choose an actual center from each optimum, the nonbinary coin if present or one B otherwise. Its residual e is a sum of at most three normalized powers through 2^s, repetitions permitted. Writing V(k,j)=Σ_{i=0}^j binom(k,i), the exact alphabet size is M(s)=V(s+1,3)+s+2. Apart from masks of weight at most three on positions 0 through s, there can be a carry to 2^{s+1}, with zero or one remaining coin from the original s+1 positions.

The fixed shift 1189 cannot equal the difference of two nonnegative binary numbers of weight at most three each. Cancel all shared bits. The largest remaining bit P occurs with positive sign, and the negative bits total at most 7P/8. Thus P≤8·1189<2^14. The independent program checks all 470 subsets of size at most three of the lowest fourteen powers and finds no such difference.

Sites 1189Q apart have distinct centers. Each ordered pair of normalized residuals fixes their nonzero signed center difference, and so permits at most two ordered center pairs. A center and its residual determine the first site. The wholly aligned width is therefore at most 1189+2M(s)^2. Upon including the advance to the first fractional site and at most 7Q further, the total sum of stage charges from s onward is

    2^(−s) Σ_{j=0}^6 2 Δ^j P(s),   P(s)=1196+2M(s)^2.

The two evaluations used here are 31501981/268435456 from s=30 and 43455089/8589934592 from s=36. Neither bound uses a rank-three mask-difference prohibition.

## Integer-dual bounds for 28 through 35

For the eight preceding dimensions use the exact aligned-center bin dual from HEIGHT_THREE_CORRIDOR.md with the rank-four residual alphabet. All masks of at most three distinct normalized binary powers in positions 0 through 14 are protected at every involved center C. For three bits their total is <B/8192 and their least digit has normalized dimension at least 14. From a physical test window ending at or below 2A−0.43B, adding such a mask leaves more room than the independently established rank-three travel G(14)B=(895917/2097152)B. A failed three-bit mask would thus give an impossible rank-three ray. Smaller masks are already protected globally. It follows that no two distinct involved centers have normalized positive difference equal to a difference of these protected masks.

For a group of d=10240 possible center coordinates, let b_i be the maximum number of test sites covered by any one location in that group (shift 5120). Let D be the above prohibited-difference set and let K=2·#{a∈[1,d):a∉D}. If k_i actual centers occupy group i, then Σ binom(k_i,2)≤K by difference multiplicity. At any positive price p with denominator m, a valid upper bound for the covered site count is

    floor((pK + Σ_i max_{k≥0}(m b_i k − p binom(k,2)))/m).

The eight strict integer bounds are recorded in height4-bulk.json. The companion checker reconstructs the exact residual set twice. Its independent dual replay computes each block maximum from the block's first position and all entry events in the block using binary searches against sorted residuals. It verifies the strict inequality at each row and checks the polynomial tail recurrence.

The eight charges plus the fixed-shift tail from s=36 total 481660943/17179869184 times B, less than 0.029B. From N≤2A−0.46B, every tested site therefore stays below 2A−0.43B. Every terminal fractional drop to height three also stays sufficiently far below 2A for its separate G(28) bound. Otherwise dimensions strictly increase while dyadic step exponents strictly decrease, which cannot continue in the positive integers. This proves the stated high-dimension exclusion only.

Replay with

    python publication-audit/check_height4_bulk.py
