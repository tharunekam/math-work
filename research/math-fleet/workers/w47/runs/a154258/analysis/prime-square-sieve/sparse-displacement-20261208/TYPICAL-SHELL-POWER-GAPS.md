# Exact logarithmic distribution of the nearest eligible shift at every prime square

Let S be the set of distinct F_i+F_j² with i,j at least 2 and at least one of F_i,F_j odd. For an integer m let S_m=S intersect [1,2m], so m²+u is in the original open H2 square shell for each u in S_m. For u in S_m let G₊(u) and G₋(u) denote the least positive distance to, respectively, a larger and a smaller member of S of the same parity. Take a missing distance as infinity. Let G(u)=min(G₊(u),G₋(u)). All three quantities refer to the whole unbounded shift set S. Write α=(1+√5)/2 and H=log_α m.

For each G* in {G₊,G₋,G}, simultaneously and uniformly in 0≤θ≤1,

    #{u in S_m : G*(u)>m^θ} = (4/9)(1−θ)² H² + O(H).
    |S_m| = (4/9) H² + O(H).

All constants are absolute. If G* is the maximum of the two directional distances the same count holds. On all but O(H) distinct inputs the original index pair is unique and both directional gaps are within absolute constant factors of α^min(i,2j).

## Separation for the actual input

Use the four-term norm argument in FULL-SHELL-DIFFERENCE-STABILIZATION.md, with G₀=12 and T the least integer with α^T>14(5B+11). Fix a representation u=F_i+F_j² with MIN=min(i,2j)>T+4G₀ and |i−2j|>3G₀. Suppose |u−(F_s+F_t²)|≤B, with arbitrary s,t≥2. The argument splits the labeled ordinary and doubled-square exponents at gaps exceeding G₀ above the cursor starting at T. The two fixed exponents exceed T+4G₀, hence both are in the high zero clusters. Each cluster has at most four terms and diameter at most 3G₀. The two fixed exponents therefore belong to different clusters. Each needs at least one other term for its sum to vanish. There are only four terms available, so each cluster contains one of the original positive terms and exactly one competing negative term. Their coefficients have magnitudes in {1,√5}. Equality between different magnitudes would identify an algebraic unit α^k with an element of absolute norm 5 or 1/5. Thus ordinary labels match ordinary labels, squared labels match squared labels, and each pair of exponents is equal. The competing original indices are exactly (i,j).

Choose an absolute integer C large enough that MIN>C and B=floor(α^(MIN−C)) imply T(B)+48<MIN. Such a C exists because T(B)≤log_α(B+1)+O(1). This yields uniqueness and an absolute lower bound c α^MIN for both directional gaps and even for unrestricted-index, unrestricted-parity distinct shifts. No averaging or primality input enters this step.

For the upper bounds suppose i,j≥6. If i≤2j, change i by +3 and −3 separately while fixing j. If i>2j, change j by +3 and −3 instead. Both indices stay at least 2; parity of each Fibonacci value is preserved by the period three of the Fibonacci sequence modulo two. Strict monotonicity at these indices gives two distinct shifts on the desired sides. The Binet or elementary geometric bounds F_k≤α^k show both distances are ≤C' α^MIN for an absolute C'. The corresponding residuals m²+u−v are positive and at least 3 as soon as m is large, since α^MIN=O(m). All the constructed residuals are odd when m is odd.

## Uniform count of distinct inputs

Every eligible pair producing u≤2m lies in the exponent square i,2j≤H+C₁; the square i,2j≤H−C₂ with i,j≥2 is contained in the range for absolute C₁,C₂. These inclusions follow from cα^k≤F_k≤Cα^k for k≥2. Only O(H) pairs are lost to the strips i or 2j bounded by a fixed constant, or |i−2j|≤36. Each remaining pair represents a globally unique integer by the separation lemma at B=0. Arbitrary excluded pairs contribute at most O(H) additional distinct shifts.

For each good pair, log_α G* differs from MIN by at most an absolute constant. At every θ there are O(H) pairs with |MIN−θH| bounded by that constant; the implied constant is independent of θ. Counting ordered (i,j) with θH<i≤H and θH<2j≤H gives one half of (1−θ)²H² plus O(H). The admissibility condition removes pairs with both indices multiples of 3, exactly one ninth up to O(H), uniformly for these rectangles. This proves the two displayed formulas, including the endpoints. Each shift parity separately has coefficient 2/9 and the same normalized distribution (both Fibonacci summands odd for an even shift; exactly one odd for an odd shift).

## Consequence for the original H2 obstruction

At every sufficiently large prime m, a proportion (1−θ)²+O(1/log m) of all distinct original eligible inputs admit no competing odd residual within m^θ of the prime square. Indeed r=m²+u−v is odd if and only if v has the same parity as u, and r=m² occurs exactly at v=u. Membership in the two-sided gap event is exactly the asserted absence of any such r for 0≤θ≤1 and m sufficiently large. In particular at least 1/4−O(1/log m) of the inputs have no competing odd prime within √m, at every large prime root. The median logarithmic gap divided by log m tends to 1−1/√2. For an asymptotically full fraction, both one-sided distances are m^(1−o(1)) or smaller and governed by the actual smaller exponent as above. This describes the first possible alternative, irrespective of primality. The global H2 prime-existence assertion remains open.
