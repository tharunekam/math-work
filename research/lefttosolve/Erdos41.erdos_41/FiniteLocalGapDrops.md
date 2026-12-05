# Positive-frequency logarithmic drops in successive integer B₃ gaps

For any centered finite integer B₃ row 0=a₁<⋯<a_k put D=max a_i/i³ and g_i=a_(i+1)−a_i. Use the dyadic rank band from FiniteNormalizedGapGrowth.md,

    8k^(1/3) ≤ m ≤ k^(5/12)/4,     a_(2m)≥2a_m.

Call the qualifying m good. For large k the upper endpoint satisfies 4m≤k. Put

    Q_m = max{ g_i/g_j : m/2≤i≤j≤4m−1 }.

There is an absolute constant C for which **Σ_(good m) 1/Q_m ≤ C D**. If D≤D₀ for a fixed D₀, at least c_(D₀) log k distinct good m satisfy Q_m≥c_(D₀) log k. These are actual earlier-to-later drops of a logarithmic factor in a rank window of multiplicative length eight. In particular

    Σ_(i in these rank windows) max(0,log(g_i/g_(i+1)))
       ≥ c_(D₀) (log k)(log log k)

where on the left each global consecutive pair of gaps is counted at most once. This applies uniformly to individual finite rows; the locations and the row need not be fixed as k increases.

## Harmonic packing

Take H=k. For a good m consider the ≥m²/8 unordered pairs with positive indices m/2<i≤j≤m. Their sum s satisfies s≤a_(2m) and s−H>a_j as before. Every consecutive gap at indices from m/2 through 2m−1 is at most 32 D Q_m m². Indeed each such gap is at most Q_m times *every* gap at indices 2m through 4m−1, whose mean is (a_(4m)−a_(2m))/(2m)≤32Dm².

Consequently the number of entries in (s−H,s] is at least H/(32 D Q_m m²)−1. An endpoint issue when s=a_(2m) only adds that last entry: all portions of the interval still use the gaps in the specified range. Also its lower endpoint exceeds a_(m/2), so earlier gaps cannot intervene. The number of signed integers used by this good scale is at least

    H/(256 D Q_m) − m²/8.

To justify the subtraction even when the per-pair lower bound is negative, multiply the *nonnegative* bound max(0,H/(32 D Q_m m²)−1) by m²/8 and then discard the maximum. Every signed value is in [0,H) and is unique across all the good scales, with its two sorted positive values and larger negative value recovered as in FiniteNormalizedGapGrowth.md. Summing gives

    Σ_(good m) 1/Q_m ≤ 256D (1 + (Σ m²)/(8H)) ≤ 512D,

using the geometric sum of m² over the indicated dyadic band. No global bound on the individual gaps is needed.

## How many good scales there are

For each rank i≥2 we have i³/18≤a_i≤D i³. At every dyadic m the ratio a_(2m)/a_m is at most 144D. Over t consecutive dyadic m the product is at least 8^t/(18D), while all nongood ratios are less than two. Thus if g is the number of good scales,

    4^t ≤18D (72D)^g.

Here 72D>1, since already a₂≥1 gives D≥1/8. The band contains t≥(log₂ k)/12−6 scales. For fixed D≤D₀ this proves g≥c_(D₀)log k for large k. The harmonic inequality then ensures that at least g/2 of these have Q_m≥g/(1024D); otherwise more than half the harmonic summands would exceed 1024D/g. This gives the claimed local drops.

For every m choose indices i≤j realizing Q_m. The sum of positive log decreases along the consecutive gaps from i to j is at least log Q_m by telescoping. The dyadic windows [m/2,4m] have overlap multiplicity at most four. Sum over the positive fraction with logarithmic Q_m and divide by four. This proves the total-variation conclusion and in particular yields at least c_(D₀) log k distinct strict decreases.

## Extension of the convex-row result

For fixed Q≥1, assume every earlier gap in the row is at most Q times every later gap. Then D≥c_Q log k, as for exactly nondecreasing gaps. For each dyadic m put s=(1+ceil Q)m. All gaps at indices j≥m dominate a_m/(Q(m−1)), since a_m is the sum of the first m−1 gaps. Hence a_s≥2a_m. Every gap at an index between m/2 and s−1 is at most Q times the mean of the next s gaps, which is at most Q a_(2s)/s≤8Q D s². On dyadic scales in the same band with 2s≤k, the signed window therefore yields at least c_Q H/D−O(m²) integers per scale, exactly as above. There are order log k such scales for fixed Q. Summation gives D≥c_Q log k. This establishes a true growing finite cubic obstruction for rows satisfying this global bound on downward gap distortion. Unrestricted cubic deadlines remain open.
