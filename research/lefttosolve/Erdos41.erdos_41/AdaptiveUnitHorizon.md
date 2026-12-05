# An integer smoothing obstruction at rank 115,000

There is no strictly increasing nonnegative ordinary B₃ row a₁,…,a₁₁₅₀₀₀ satisfying aᵢ≤i³ for every rank. The earlier 175,000 obstruction used unweighted counts of small old differences and twelve pieces per smoothing interval. Here a decreasing weight on the padded signed outputs gives a smaller discrepancy cost, and a range-sum computation exactly distributes every integer smoothing shift. The unrestricted claim for arbitrary cubic multipliers is still open.

## A weighted estimate for the old differences

Let h be a positive integer, D the positive differences between row sites, and G=2∑_{d∈D}(h−d)₊/h². The Sidon property makes each positive difference a distinct ordered pair x−y with x>y. Let φ be any nonnegative decreasing function on the positive integers with finite support, and choose 2≤k≤n. Suppose a rational α>0 satisfies

    h−d ≤ α ∑_{i=2}^k φ(d+i³),             1≤d<h.

Each gap d=x−y can be padded by all z among the first k sites except y, producing s=d+z. The sum of their φ-weights is at least the displayed sum: use z=aᵢ≤i³ and omit at worst the largest summand. Any noncancelled signed value s=x+z−y determines the negative site y and the unordered pair {x,z} by ordinary triple uniqueness. (For an equality, append the negative site from the opposite side; the negative site cannot equal either positive site on its own side.) At most one additional occurrence can arise, by swapping x and z. A genuine duplicate requires both to belong to the first k sites, with y smaller than both; thus there are at most binom(k,3) duplicates. It follows that

    G ≤ (2α/h²) (∑_{s≥1} φ(s) + binom(k,3)φ(1)).

For the first certificate set h=875³, k=780, m=2048, W=ceil(h/m), J=m+4, and let the weight at sites (j−1)W<s≤jW be floor(10⁶ (J−j)^(2/3)) for 1≤j≤J, zero thereafter. The integer cube root computes this exactly. In each bucket tW<d≤(t+1)W the right side is bounded below by evaluating at (t+1)W; the left side is at most h−tW. The maximum of these finitely many ratios certifies α. The shape is inspired by ∫₀^{x^(1/3)}(x−u³)^(2/3)du proportional to x; this identity is unnecessary for the discrete checker.

## Pair smoothing and physical bins

Use the ordinary four-coordinate discrepancy estimate of HalfMillionUnitCubicHorizon.md. If λᵢ and vᵢⱼ are nonnegative integer vertex charges and symmetric pair weights with 2vᵢⱼ²≤λᵢ+λⱼ, put L=∑λᵢ and Λ=max λᵢ. Define V(t)=h⁻¹∑vᵢⱼ 1_{1≤t−aᵢ−aⱼ≤h}, and E=∑V(t)². Then

    E ≤ 2L+2nL/h+2nΛG.

For completeness, each primitive nonzero discrepancy contributes at most 2L. At a nonzero old difference x−y all pairs on opposite sides share a site z by B₃; their mass is at most 4∑vₓ𝓏vᵧ𝓏≤2L+n(λₓ+λᵧ). The zero discrepancy contributes ≤2∑vᵢⱼ²≤2nL. The triangular overlap weights sum to one.

Partition ranks by r←min(n,max(r+1,floor(501r/500))). For a right endpoint r use λ=floor(10¹⁶min(1,(1900/r)^(6/5)(1−r/n)³)); an integer fifth root evaluates it. Set vᵢⱼ=floor(sqrt(floor((λᵢ+λⱼ)/2))). Partition physical sites at floor(h/16), followed by repeated ceilings of 501/500 times the preceding endpoint, through 2n³+h.

For each pair of rank blocks with right endpoints r,s and their appropriate ordered multiplicity, the model pair sum b=r³+s³ is at least each actual sum. Distribute every weighted smoothing atom at the integer sites b+1,…,b+h. For each physical bucket the overlap size is exact. A bucket partly intersected by a left or right endpoint is credited directly. Fully covered intermediate buckets receive a constant density using a difference array, so each block pair requires only two adjustments for all its interior buckets.

Merge consecutive buckets whenever their mass/width ratios increase. The final decreasing test g is equal to that ratio in each merged bucket. If the bucket masses and widths are Mⱼ,Wⱼ, then h∑Vg≥∑Mⱼ²/Wⱼ by pair-sum dominance and monotonicity. Since ∑g²=∑Mⱼ²/Wⱼ, Cauchy–Schwarz yields h²E≥∑floor(Mⱼ²/Wⱼ).

## Exact separation

Run `node verify_adaptive_unit_horizon.js`. The model has 3509 rank blocks, 9061 physical buckets, 3002 pooled test buckets and 13,225,000,000 ordered rank pairs. Its lower bound on h²E is

    49686276911269676076938941918168855835.

The upper bound for E is

    3642563555436660373044396130982037469734940528869628906250
    / 32922167952016846843063831329345703125.

The lower bound exceeds h² times this ratio by more than 620 parts per million. The arithmetic uses exact integers. The square-root starting approximation is corrected until the two consecutive integer-square inequalities hold. The bucket scan uses JavaScript numbers only for checked safe integers and indices. The output gives the actual integer gap ratio, charges, and assigned masses. This is a finite mathematical certificate; it does not claim a complete pin-checked Lean integration of these new parameters.
