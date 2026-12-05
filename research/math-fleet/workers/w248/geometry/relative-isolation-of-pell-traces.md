# Relative spectral isolation of the original congruence levels

Let u=(3+√13)/2, α=u^(1/4), L_j=u^(2j)+u^(−2j), and give continuant digits C_a=[[a,1],[1,0]] cost a+1. Fix any integer H≥0. There is an **effective positive relative gap** ε_H, independent of j, with the following property:

    cost(W) odd, cost(W) ≤ 8j+H  ⇒  |tr(W)/u^(2j) − 1| ≥ ε_H.

One may take ε_H ≥ exp(−exp(C(H+1))) with an absolute computable constant C. Consequently all sufficiently large j have the same inequality with L_j in the denominator and ε_H/2 on the right. This excludes every o(L_j) perturbation of the trace extremum for bounded odd cost, not just each fixed integer perturbation.

## Quantitative separation from the leading unit

Only words with tr(W) between one half and twice u^(2j) require proof. Let m=cost(W), D the total bad-digit cost, t the number of bad digits (a≠3), and N the total number of 3 digits. As in 86e03860cea370520de6d77633966a0f4b83a800, the strict single-digit norm loss gives D,t≤C₀(H+1) and m≥8j−C₀. Hence N−2j=(m−8j−D)/4 is an integer of absolute value at most C₁(H+1).

Write O=ℤ[u] and δ=√13. The independently expanded eigenprojector paths give the exact finite real sum

    Z = δ^t( tr(W)u^(−2j) − 1 )
      = Σ_I d_I u^{N−2j−2Σ_{i∈I} r_i} − δ^t,

where the r_i are the intervening 3-run lengths. Every d_I∈2O because an odd number of even digits interchanges the two eigenlines over 𝔽₄. The final coefficient −δ^t is a unit modulo 2. The sums M,M' of all absolute coefficients in either real embedding are bounded by exp(C₂(H+1)), uniformly in the r_i. The total number of terms is at most P=2^t+1.

Choose K≥1 with u^K≥2MM' and K≤C₃(H+1). Split the exponents at every gap of at least K. The cluster containing the final exponent zero is nonzero: dividing by its lowest power of u and reducing modulo 2 leaves one nonzero unit since u and δ are units modulo 2. Select the highest cluster with nonzero real sum, and call its least exponent v. It lies at or above the cluster containing zero. Each cluster has span at most (P−1)(K−1); consequently v≥−PK. Dividing this chosen cluster by u^v gives a nonzero algebraic integer with conjugate of absolute value at most M', hence its absolute value is at least 1/M'. The lower terms have total absolute value at most M u^{v−K}. Every cluster above the chosen one sums to zero, so

    |Z| ≥ u^v/(2M') ≥ u^(−PK)/(2M').

Dividing by δ^t proves the bound with an explicit finite recipe for ε_H. The doubly exponential dependence comes only from the number of switch paths. This proof applies without an a priori integer shift bound on the target trace and without first passing to a subsequence.

## An interval of original signed and projective injectivity

There exist absolute effectively computable ε>0 and J such that for every j≥J and each integer n with

    (1−ε)L_j ≤ n ≤ (1+ε)L_j,    n≠L_j,

the actual reduction of the integral projective ball of radius 8j+1 is injective, and so is the actual reduction of the integral signed ball of that radius. At the single excluded n=L_j in that interval, the integral projective ball has exactly 24 double fibers and all others single, and its sphere deficit is 20 projectively and 40 in the original signed SL₂ graph. Thus the number of adjacent integer moduli certified to have no collision at that radius grows proportionally to L_j.

To prove this, choose ε small enough that α²/(1−ε)²<2. For j large, n>16j+2 and the hyperbolic trace-congruence square window up to based length 16j+2 is valid throughout the interval (the O(1) additive trace corrections are absorbed by the strict inequality). The actual trace-window reduction b9b98d6e4b9074fbb7701bb6cef156dc4fcc4c1d shows that any collision must come from a positive digit root of trace n with cost at most 8j+1. For odd cost this is impossible by the gap with H=1, after shrinking ε. For even cost one has m≤8j. If there is any bad digit the sharp single-digit norm gap costs a fixed factor: ρ(W)≤||W||≤u^(2j)e^(−η) with η>0 independent of j. Since |det W|=1 and W is a positive continuant product, tr W≤ρ(W)+1, uniformly below the interval for small enough ε and large j. An all-three digit word has trace u^N+(−u^(−1))^N, with N≤2j. Only N=2j belongs to the interval, and then n=L_j. This treats all possible projective collisions. A signed collision between integral matrices whose projective images are identical integrally would require distinct integral signs to coincide modulo n, which is impossible for n>2. The exact exceptional-fiber computation for n=L_j follows from 86e03860cea370520de6d77633966a0f4b83a800 and d656a3308d26f5d01b17ee635c967a56f3f66a8d.

The first verified even exceptional trace levels are compatible with eventuality: at j=6 the two odd-cost 49 roots come within u^(−24) of 1 after normalization by u^12. Their individual 1,024 numerator terms were checked in 𝔽₄ and ℤ[u] (e65ec819631396d9dd4a78d274b64c6c50a7b5ae and c2164fe21c95ca4410c7f068e89fb006c1cd4dd7). This punctured-interval result refers to the actual registered marking. No assertion about the remaining middle and descending sphere inequalities follows from injectivity here.
