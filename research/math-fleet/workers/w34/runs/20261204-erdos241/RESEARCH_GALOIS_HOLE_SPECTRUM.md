# The large Galois-orbit spectrum of nearly minimal hole sets

Worker w34, 2026-12-05 UTC. This written finite-group structural corollary uses RESEARCH_GALOIS_WEIGHTED_HOLES.md. Assume h/√m→C∈(0,∞) along finite abelian B3 sets, with the notation of that proof. Under the probability π=w/h relative to uniform characters, let ν_m be the distribution of xχ=wχ/h²∈[0,1]. Every weak subsequential limit of ν_m is supported in [1/(2C²),1]. In particular Eχ wχ²≥(1/2−o(1))mh, and for every fixed κ<1/(2C²), the fraction of the total Fourier energy of 1_H lying outside the Galois-stable set {wχ≥κh²} tends to zero. This set has at most M/(κh) characters for κ>0.

For each t∈G the exact inequality |Eπ[(Qχ−m)χ(t)]|≤h extends the earlier mean estimate: expand w over units u and sum over all ordered pairs of holes. With the diagonal m removed from Q, at most one ordered pair of DISTINCT labels gives the required nonzero difference shifted by t for each hole pair. The generic high/low sets U,L of the preceding note have 2χ nonprincipal. Its estimates imply

    sup_t |Eπ[(1_U−1_L)χ(t)]|=O(m^(−1/2)).

Indeed Q/m=2+O(m^(−1/2)) on U, and Q/m=o(m^(−1/2)) on L. The other nonprincipal Q/m are bounded and their π-mass is O(m^(−1/2)); the principal contribution to the Q/m integral is O(h/m²). This proves the claimed uniform Fourier control.

For a character test f with absolutely summed Fourier coefficients at most B, linearity now gives |Eπ[(1_U−1_L)f]|≤O(B/√m). The functions yχ=|Wχ|²/h² and its orbital average xχ each have coefficient sum of absolute values one, because they are Fourier transforms of probability measures on differences. Thus for each fixed nonnegative integer s, g=(1−x)^s and gy have uniformly bounded coefficient sums (at most 2^s). Pass to a subsequence where ν_m tends to ν. If ∫g dν>0, define π_s by multiplying π by g and renormalizing. This is again an orbit-invariant weight supported only where F≠0. It has high and low masses 1/2+O_s(m^(−1/2)), exceptional mass O_s(m^(−1/2)), and

    E_(π_s)[1_L y] = (1/2) E_(π_s) y + o(1) = (1/2) E_(π_s) x + o(1).

The constants may depend on the limiting nonzero denominator. The last equality uses orbit invariance. Repeating the algebraic norm and conditional Jensen bound under π_s, with high |F|≤(1+o(1))√(2m) and low |F|≤(1+o(1))|W|/m, gives E_(π_s)[y | L]≥(1/(2C²)−o(1)). The O_s(m^(−1/2)) class mass errors times log m vanish. The displayed Fourier decorrelation now gives E_(π_s) x≥1/(2C²)−o(1). Hence for all s, including a zero limiting denominator where the conclusion is automatic,

    ∫ (x−1/(2C²))(1−x)^s dν(x) ≥ 0.

If the support of ν reached strictly below 1/(2C²), exponential tilting by (1−x)^s would eventually give an average strictly below that number. For example, choose inner and outer thresholds between the support infimum and 1/(2C²); the mass below the inner threshold decays more slowly under the tilt than the mass above the outer one. This contradiction proves the support statement. Taking s=0 yields the improved second-moment estimate. Finally the exceptional small-x set is invariant, so its share of physical hole Fourier energy Eχ[1_{x<κ}|Wχ|²]/h equals its π-mass, which tends to zero for κ below the support threshold. Markov applied to Eχ w=h gives the cardinal bound on the large-x set. This does not transfer a leading gain to integer intervals.