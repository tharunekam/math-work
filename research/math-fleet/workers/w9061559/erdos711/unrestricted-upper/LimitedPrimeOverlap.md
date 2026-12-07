# Distinct representatives when each prime divides few steps

Suppose D has m distinct positive periods in one dyadic interval (X/2,X], and each prime divides at most λ periods of D, with 1≤λ≤m. There is an absolute C such that, for any independently chosen integer progression for each period, a length of

    k ≥ C [ (λm)^(1/3) + λ ]                                    (1)

suffices for a system of distinct representatives. The actual scale X and the distance between starting points do not enter (1). In particular, a fixed upper bound on the number of steps divisible by any one prime suffices for k=O(m^(1/3)), even when different steps have arbitrarily large common divisors.

Consider a Hall-deficient subfamily D' with r rows, whose integer union before folding has size <r. Let L be the greatest even integer ≤k. It suffices to work with L≥4, and we have L≤r. Folding modulo XL as in UnboundedProgressionExpansion.md preserves L consecutive sites per row, yields a union of s<2r and puts it in a block of 2XL. Let M_b count the steps divisible by b. For b>1, a prime factor of b shows M_b≤λ. Put M_1=r.

The pairwise gcd-square sum admits the upper bound

    Σ_{e≠f} gcd(e,f)²
        ≤ r² + Σ_{e∈D'} Σ_{b|e, b>1} b² (M_b−1)
        ≤ r² + (λ−1) r X² ζ(2).

For a given e, Σ_{b|e} b²≤e²ζ(2) by complementary divisors. Consequently the true two-site second moment is O(λ r L²): apply the pair-intersection bound with span 2XL and add the first moment. In the midpoint proof the multiplicity cutoff may be chosen C₁λ. Since s<2r, the high-degree cutoff rL/(Ks) still gives ≫L choices at a retained site when L is larger than an absolute constant.

Keep the endpoint sum truncated at b≤4L. Its exact arithmetic majorant is

    Σ_{e,f∈D'} B₀(e,f)
       = Σ_{b≤4L} (M_b/b) Σ_{g|b} φ(g) M_g
       ≤ r² + λ r Σ_{2≤b≤4L} 1/b + 4 λ² L.

The identity follows by reversing both divisor sums; the term b=1 is r². For b>1 the inner sum is at most r+λ(b−1). Using L≤r and log(4r)≪√r, the middle term is O(r²+λ²r), for example by 2xy≤x²+y². The whole expression is O(r²+λ²r). Double endpoint averaging incurs only the constant-factor change from s/r<2; the diagonal energy is at most 2r². The surviving midpoint count thus yields

    r L³ ≪ λ [ r² + λ² r ],     L³ ≪ λ r + λ³.

This contradicts (1) with sufficiently large C because r≤m. Applying Hall completes the proof. For λ=1 the quantitative union estimate in CoprimePeriodSets.md is stronger. For fixed λ>1, (1) allows genuinely non-coprime steps with no density assumption in the ambient interval.
