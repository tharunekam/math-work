# A logarithmically weighted gap series for every integer B₃ sequence

Let f be an increasing nonnegative integer B₃ sequence, write rᵢ=i+1, Δᵢ=f(i+1)−f(i), and let ℓᵢ=log₂(i+1). Fix any integer Q≥131072³ and n≥1. Select indices with Δᵢ>2⁻²⁰rᵢ²ℓᵢ^(1/3). Then

$$
 \sum_{2^Q\le i<2^{2^nQ}\atop \Delta_i>2^{-20}r_i^2\ell_i^{1/3}}
       \frac{\Delta_i}{r_i^3\ell_i}
       \;\ge\;\frac{n}{6427330560}.
$$

In particular the series on the left diverges for every increasing B₃ sequence. Its partial sums grow at least on the order of log log N. The threshold on an individual gap is evaluated at its own absolute rank.

For j=0,…,n−1 put q=Q2^j. The adjacent rank layers [2^q,2^(2q)) partition the displayed interval, and q≤ℓᵢ≤2q on each layer. The verified moving first-moment theorem gives a lower bound q/(486·6612480) on the sum of Δᵢ/rᵢ³ over local normalized gaps exceeding K=floor(floor(cuberoot q)/131072). The cutoff estimate gives floor(cuberoot q)≤262144K, while q^(1/3)<floor(cuberoot q)+1≤2 floor(cuberoot q). Thus K≥2⁻²⁰ℓᵢ^(1/3) throughout the layer. Dividing by ℓᵢ costs at most 2q and gives 1/(972·6612480) from each layer. The finite integer formulation in MovingGapLogLayers.lean uses one common denominator for all n layers, multiplying the finitely many individual cutoffs and applying monotonicity of integer-scaled weights.

More generally, for any real p≥1, on the same selected indices,

$$
 \sum \frac{\Delta_i^p}{r_i^{2p+1}\ell_i^{1+(p-1)/3}}
 \;\ge\;\frac{2^{-20(p-1)}n}{6427330560}.
$$

This follows term by term from the selected-gap threshold, including all noninteger real p≥1. The finite derivation uses only the first-moment estimate.

If additionally f(i)≤[d(i+1)]³, summing over all indices in a single block [2^b,2^(b+1)) gives an upper bound 27d³/b for the first-moment series, by telescoping the gaps and using the smallest denominator in that block. Summing in b gives O_d(log log N) through rank N. In this case the selected gaps alone achieve this order of growth. In particular they account for a positive lower asymptotic fraction of the total logarithmically weighted first moment.

The underlying moving theorem and explicit cube-root cutoff have pinned kernel receipts in moving-growing-threshold-and-signed-budget-check.json. The separate simultaneous integer-rounding theorem is staged for a kernel check. No upper asymptotic bound for general uncapped B₃ sequences or solution of Erdős 41 is claimed.
