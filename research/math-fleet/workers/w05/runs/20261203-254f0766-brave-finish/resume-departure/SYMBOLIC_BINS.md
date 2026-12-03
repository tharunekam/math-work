# Exact signed-difference counts and bin moments without listing denominations

The finite six-height application is at the end. This symbolic gate also accepts other heights and supplied protected-mask capacities. It makes no assertion that a tested gate always succeeds.

Use the one-high window framework of HEIGHT_FIVE_CORRIDOR.md. Suppose a rank-h ray of dyadic step Q and start N≥B is tested at W=2^w consecutive sites below 2A, where B/Q=2^s, 0<w<s. Unless the fractional transfer applies, its targets use actual centers C≥B in the same affine Q-grid and aligned residuals e=(n−C)/Q. These satisfy 0≤e<3·2^s, since n<2A<4B. The fewest binary coins through B needed for eQ have cardinality floor(e/2^s)+wt(e mod 2^s). This follows by carrying every repetition below B. Thus the residual alphabet is contained in precisely those e in the stated range with this count ≤m=h−1.

## Deterministic signed-digit count

Take center bins of D=2^v consecutive sites, 0<v<s. Distinct centers in one bin have positive difference δ<D in units Q. A signed expansion δ=Σ ε_i2^i using positions 0,...,v and ε_i∈{−1,0,1} forbids δ if both sign masks are protected at their respective actual centers. For each i=v−1,...,0 suppose that adding a new plus or minus digit there is allowed when the cumulative count on its sign after including that digit is at most cap_i. These capacities are nondecreasing when reading from most significant down, and every cap is at least one. At top i=v the only optional sign is a single plus. All normalized sign sums are <2^(v+1). The rank-step test of HEIGHT_FIVE_CORRIDOR.md verifies protection for each allowed sign mask whenever prior rank corridors leave at least that much additional physical reserve. The equal multiset-total contradiction works for any two protected weights: if they have different lengths the longer cannot be optimal, and if equal uniqueness forbids two optima.

For an integer δ in [0,2^v) write its bits b_i. The digit equation reads b_i+c_i=ε_i+2c_(i+1), where c_i∈{0,1} and c_0=c_(v+1)=0. Reading high-to-low, a processed prefix has a Pareto frontier of cumulative positive and negative counts for each possible lower carry. Domination in both counts never improves any later extension, so keep only nondominated pairs. After the extra top zero bit b_v=0 the two frontiers are A={(0,0)}, B={(1,0)}. For the next digit let M consist of the nondominated pairs in A+(1,0) and B+(0,1), discarding a new sign count greater than cap_i. If b_i=0 the updated frontiers are (A,M). If b_i=1 they are (M,B). These statements follow by checking the two possible c_i in the digit equation. Since final c_0 must be zero, a word succeeds exactly when its final A is nonempty. Count words by propagating multiplicities of identical frontier pairs. The number L of unrecognized differences is 2^v minus the accepted word count, since zero is accepted. All other positive differences below D are forbidden. Therefore across every bin the total number of pairs of distinct actual centers satisfies Σ binom(t_i,2)≤K=2L by difference multiplicity two. This counts ordinary signed binary witnesses of either sign carry, including many not in nonadjacent form.

## High-part histogram

Let V(n,a)=Σ_{0≤i≤a}binom(n,i), zero at a<0. In center coordinates relative to the first test site, put z=−(C−N)/Q. The center may pay at the targets for which e belongs to [z,z+W). Partition z into D-bins. A valid upper weight b_i for a bin bounds the maximum such count over all its integer z. Enlarging a bin by its **right endpoint for evaluating its weight** is permissible while the actual centers stay in their original disjoint bins.

First take w≥v. Consider consecutive W-blocks of residuals with high normalized part q and q+1. On each block the admissible low w-bit words form a Hamming ball of radius a or b about zero. For a real block 0≤q<3·2^(s−w), the radius is m−floor(q/2^(s−w))−wt(q mod 2^(s−w)), truncated below at −1. All outside blocks have radius −1. An interval of W consecutive residuals starting in the q-block consists of the suffix of the left block and the equally indexed prefix of the right. At position x the count is

    V(w,a) + H_b(x) − H_a(x),

where H_a(x) counts low w-bit values less than x of weight at most a. The difference is nondecreasing for b>a and nonincreasing otherwise, since the two mask families are nested. Thus the maximum weight under the endpoint enlargement is at one endpoint tD or (t+1)D for each t=0,...,2^(w−v)−1. When w<v instead group residuals by D-blocks. The W consecutive low w-bit values do not repeat, and one interval sees at most two adjacent D-blocks. An upper weight is V(w,max(a,b)) using their radii defined with high dimension n=s−v. Ignoring the bits between w and v in this last upper bound is an intentional relaxation.

For n=s−max(v,w) calculate the multiplicity of each adjacent radius pair (a,b) exactly. The initial pair is (−1,m) from q=−1. Within a high sector with j=0,1,2 copies of B, a nonfinal q has t trailing ones in its n-bit residue class, followed by a zero. If its remaining n−t−1 higher bits have x ones, the two costs above the low block are j+x+t and j+x+1. There are binom(n−t−1,x) such q. At each all-ones boundary the costs are j+n and j+1, except that after the final boundary no valid block remains. Radii are m minus the respective costs or −1 when negative. Pairs for which both radii are negative contribute zero.

## Exact first and second weight moments

For w≥v, put u=w−v. For each radius pair with multiplicity as above, define

    f_j=V(v,b−wt(j))−V(v,a−wt(j)),   0≤j<2^u.

The exclusive prefix P_j=Σ_(i<j) f_i equals H_b(jD)−H_a(jD) by separating the upper u low digits from the lower v. Compute the triple (T,S,J)=(Σ f_j,Σ P_j,Σ P_j²) by halving. At length 1 it is (V(v,b)−V(v,a),0,0). The left and right half sequences are the u−1 cases with (a,b) and (a−1,b−1), clamped at −1. If their triples are (T,S,J),(F,G,H) and each length is n₀, the concatenated triple is

    (T+F, S+G+n₀T, J+H+2TG+n₀T²).

For b>a use inclusive endpoints by adding T to the first moment of the prefixes and T² to the second. This replaces the initial exclusive zero by the final T. Add the constant V(w,a) to every chosen prefix and calculate its first and second moment by expanding the square. Sum with the above high-pair multiplicities to obtain B₁=Σb_i and B₂=Σb_i². For w<v use the single upper weight for each high pair instead.

The occupied center multiplicities t_i satisfy

    W ≤ Σ_i b_i t_i ≤ B₁+sqrt(2 K B₂).

Indeed (t−1)_+²≤t(t−1) and Cauchy–Schwarz bounds the sum of b_i(t_i−1)_+. Thus `B₁ + isqrt(4 L B₂)<W` forbids complete aligned coverage. The histogram and moment recurrences use only binomial sums and small-integer function indices. The determinized signed frontier can have many states as h grows. No polynomial-in-h running-time claim is needed.

## Height six from dimension 27

The 28 frozen rows height6_high_stages.json span s=27,...,54. At each proposed ρ=milli/1000 first subtract 2^(v+1−s) from ρ to pay every signed-mask prefix. Set capacity at least two universally. At normalized dimension l=s−i, increase it to three, then four, then five whenever the applicable certified local room at that height is at most the remaining allowance. The input rank-three and rank-four rooms and independently replayed rank-five rooms are those of verify_height5.py and height5_corridor.json. As the maximal displacement of a signed prefix is strictly below 2^(v+1−s)B, weak comparison at the reserve threshold suffices. A tested center lies at most (W−1)Q above the ray start, which is accounted for separately by the stage charge.

Fractional transfer at h=6 appends at most 31Q, so the next start is at most (W+30)Q above the current start. For h'=5,4,3 respectively the new dimension satisfies s'≥s,s−1,s−2. At the same height it increases by at least one. Above s=54 the general sparse cone 7/64 with normalized room 3/64 applies, since 6≤7s/64 at s≥55. The backward maximum recurrence in verify_height6_high.py pays the stage, then the greater of the local mask bill, the three lower-rank corridors or the next six-height room. The integer replay gives

    Γ₆(27) = 2030044261/2684354560 < .757.

Hence every six-height ray with s≥27, B≤N and 2A−N>.757B is impossible. The per-dimension rational values in height6_high_receipt.json are sharper. These results are paper proofs with exact arithmetic, not kernel verification or a proof of the full characterization. The lower-dimension companion in resume-basis uses an independently computed finite bin model.
