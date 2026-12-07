# Pairwise coprime directions in a dyadic interval

Let D be r distinct pairwise coprime positive integers in (X/2,X]. Let A be any finite set containing, for each such step, an independently placed k-term integer progression, k≥4. Uniformly in X,

    r ≪ |A| [√r/k^(3/2) + r^(1/3)/k].                           (1)

In particular k≥C r^(1/3) suffices for distinct representatives even if X/r is arbitrarily large. This conclusion uses the short-divisor cutoff in the energy proof and pairwise coprimality. It does not require upper bounds for the individual divisor functions of the steps.

Let L be the largest even integer ≤k. Use the two-layer fold in UnboundedProgressionExpansion.md. It gives r progressions of length L in an interval of 2XL with union size s≤2|A|. For L≥r, any pair of rows intersects at most 1+2XL/lcm(e,f)≤1+8L/X times, by coprimality. Cauchy's inequality for the sum of the site degrees therefore gives

    s ≥ (rL)² / [rL+r(r−1)(1+8L/X)] ≥ rL/10,

since r≤X and r≤L. This already implies (1) in this range.

For L≤r, the actual two-site second moment is O(rL²): its off-diagonal row-pair term is O((L/X)² r²), since each off-diagonal gcd is one. Thus the pruning threshold for the two-site multiplicity can be an absolute constant. In the endpoint energy keep the original cutoff b≤4L (the folded interval has length 2XL) and put

    B₀(e,f)=Σ_{b|e, b≤4L} gcd(b,f)/b.

For e≠f the numerator is one. Each b>1 divides at most one e∈D, so the sum over off-diagonal pairs is at most r(r+Σ_{2≤b≤4L}1/b). For e=f, the summands equal one and the diagonal sum is at most r+4L. Consequently Σ B₀≪r², with no factor growing in X/r. At degree cutoff rL/(Ks), either r/s≤2K/L directly, or the variable-degree midpoint construction and the two endpoint averages give, with α=r/s,

    (r²/s)L³ ≪ rs + α^(−2)r²,
    L³ ≪ r [α^(−2)+α^(−3)].

Solving for α gives (1), since s≤2|A|. To obtain representatives apply (1) to every subfamily, whose size is at most r.

For m pairwise coprime steps distributed over t occupied dyadic size classes, apply (1) to each band with the same A. The sums of √r and r^(1/3) over its bands are at most √(mt) and m^(1/3)t^(2/3), by Hölder. Thus length k≥C m^(1/3)t^(2/3) suffices simultaneously for all subfamilies and all translates. More generally this last assertion requires coprimality only within each dyadic band, since the counts in (1) are added before applying Hall.

For the subfamily of prime periods ≤n, the elementary upper bound π(x)≪x/log(2x) gives, by dyadic summation,

    |D| ≪ |A| [ √(n/log(2n))/k^(3/2) + (n/log(2n))^(1/3)/k ].

To see the summations explicitly, for X between √n and 2n use log(2X)≥½log(2n) up to an absolute factor and sum geometrically; smaller X sum to O(n^(α/2)) in exponent α=1/2 or 1/3. Hence all independently placed prime-step rows admit distinct choices when k≥C(n/log(2n))^(1/3). The corresponding common-interval width for the prime moduli is O(n^(4/3)/(log(2n))^(1/3)), for arbitrary independent residue classes. This is a written corollary; no claim is made here about its optimality.

The same n-dependent bound holds for any pairwise coprime set of steps ≤n, including composites: from each step >1 in a band choose a prime divisor, giving different primes ≤X; the step 1 adds at most one. Coprimality within each dyadic band suffices for this counting argument as well. For the classical prime-modulus interval scale, compare Chen and Korsky, *Improved Bounds for Distinct Multiples in Intervals*, Theorem 1.2 (https://arxiv.org/abs/2607.26450v2). The argument above also applies directly to independently placed finite progressions with arbitrary starting points.
