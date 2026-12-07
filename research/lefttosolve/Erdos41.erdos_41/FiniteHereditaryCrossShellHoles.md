# A finite signed-label proof of the hereditary hole dichotomy

This gives explicit finite parameters for ordinary integer B₃ rows. It uses elementary interval histograms, without a tangent-law or recurrence assumption. In particular it applies before knowing whether a row has any positive lower density. The earlier `HereditaryCrossShellSpectrumHoles.md` gives a cap-free limiting statement.

Fix d,c,K,δ>0 with δ≤4 and a desired bad frequency 0<ε≤1. Let A be any finite or infinite ordinary B₃ subset of the nonnegative integers. For an integer k write T=2^k, n=T^(1/3), F_T=A∩[0,T], and Y_T=A∩(T,2T]. A terminal set W⊂Y_T and a real H are called witnesses if |W|≥δn, cT^(2/3)≤H≤2^(−J)T, and W has at most K H/n distinct positive gaps ≤H. All positive W-gaps avoid 2F_T−2F_T since a contrary equality would give equal three-term sums with different terminal sites.

The following explicit choices suffice:

    B = 17+8/c+4K,       λ=1/4,
    M = 10/ε,            I=1+ceil(log(B/δ²)/log(9/8)),           j₀=0,
    j_{r+1} = j_r + ceil(8M·2^(j_r/3)/(δ² d λ^(1/3)))   (0≤r<I),
    J=j_I.

Take consecutive integer octaves k=k₀,…,k₀+L−1, with L≥J, k₀≥J+2 and 2^(k₀/3)≥32·2^J/δ². There are at most εL octaves in which witnesses exist AND every one of the following I lower-count tests passes:

    |A∩[0,λ·2^(k−j_r)]| ≥ d (λ·2^(k−j_r))^(1/3)    (0≤r<I).

These tests do not involve averages or unknown limiting measures. In particular if a proportion greater than ε of the terminal octaves have witnesses, one preceding positive *integer* cutoff V=2^(k−j_r−2) has |A∩[0,V]|<dV^(1/3). This bounds the exact original count |A∩[1,V]| as well. A counterexample with fixed lower cubic density passes all these tests for sufficiently late k and smaller fixed d. Thus its frequency of such witnesses is bounded by ε with fully effective dependence on d,δ,c,K,ε. We count a dyadic octave once even if it has arbitrarily many choices of W,H.

## The finite orthogonal histogram argument

For a single witness give each point w/T mass 1/n, defining ν of total mass between δ and 4 on (1,2]. The upper bound follows by packing the distinct unordered three-term sums in an interval of diameter 3T. At level j replace the mass of each of the 2^j half-open bins by its constant density on that bin; write f_j for this step function, extended by zero outside [1,2]. Its energy E_j is the sum of squared bin masses divided by the bin width. Exact conditional expectation on nested equal bins yields E_j−E_i=||f_j−f_i||₂² for j≥i. In particular E_j≥δ².

Choose a dyadic width t∈(H/(2T),H/T]. The sum of squared bin masses at this width is ≤(|W|+2K H/n)/n² because common-bin pairs differ by at most H before rescaling, and each positive difference is unique. The diagonal contributes at most 4/(nt)≤8/c to the energy. The off-diagonal contribution is ≤4K. This is finer than or equal to level J, so E_J≤B. There is an r<I with 8E_{j_{r+1}}≤9E_{j_r}; otherwise multiplicative iteration gives E_J>(9/8)^I E_0>B.

Put i=j_r. Every level-i bin has U=2^(j−i) level-j children, j∈(i,j_{r+1}]. Write p for a parent count and w_u, 0≤u<U, for its integer child counts. Set P=Σp² across parents, F=Σw_u² across all children. Then E_i=2^i P/n², E_j=2^j F/n² and monotonicity and the choice of r give E_j−E_i≤E_i/8, hence 8(UF−P)≤P.

For any integer shift 0≤s≤U/4, let C_s sum w_u w_{u+s} over child pairs in the same parent. The scalar identity p²≤2xy+(x−p)²+(y−p)² follows by subtracting p² to obtain (x+y−p)². Apply it to x=U w_u, y=U w_{u+s}. There are U−s incidences per parent. Each child occurs at most twice in the error terms and Σ(Uw_u−p)²=U(UF−P). Consequently

    (U−s)P ≤ 2U² C_s + 2U(UF−P), from which 4U C_s≥P.

For each old site a≤λ2^(−i)T take s=⌊a/(T·2^(−j))⌋≤U/4. Every counted pair of level-j bins has |a+y−z|≤2tT for every choice of physical representatives y,z, where t=2^(−j). The ordered pair mass, divided by n², is ≥C_s/n²≥δ²t/4. Dropping all repeated pairs y=z costs at most |W|/n²≤4/n≤δ²t/8. Each old vertex with a/T≤λ2^(−i) therefore leaves at least δ²t/8 normalized nonrepeating pair mass. The corresponding old mass is ≥d(λ2^(−i))^(1/3) by the rth lower-count test. Since λ<1/2 these old sites lie in [0,T/2].

## The charge that cannot repeat across shell configurations

Define Q_{k,j} as the number of triples with a∈A∩[0,T/2], b,b'∈Y_T, b≠b', |a+b−b'|≤2·2^(k−j), divided by 2^(k−j). The preceding lower bound gives

    Q_{k,j} ≥ (δ²/8) d (λ·2^(−j_r))^(1/3)        (j_r<j≤j_{r+1}).

Summing on this interval costs at least M to each octave possessing a witness and passing the finite list of lower-count tests.

Fix ℓ=k−j≥0 and write U=2^ℓ. For different such k the b-shells (2^k,2^(k+1)] are disjoint. All the triples counted at this fixed ℓ have distinct signed labels a+b−b' in [−2U,2U]. Equality of two labels forces equality of the negative sites and of the positive multisets by ordinary B₃: b' is outside its own positive multiset. The larger positive site is always b, which fixes the orientation across different octaves. Thus the sum of Q_{k,j} on this diagonal is ≤(4U+1)/U≤5. There are at most L+J diagonals in the entire finite array. Its total cost is therefore ≤5(L+J); comparing it with M times the number of qualifying octaves proves the bound.

The lower hypothesis fails for many sparse rows; that failure is itself a directly located small counting ratio. For general rows this theorem leaves a specific possibility: a cubic-density candidate can pass the lower tests by arranging its terminal vertices into many tight common-hole cliques at almost every octave. The theorem makes explicit which old scales and which exact mixed labels enforce that alternative.

## A fully effective estimate independent of every old count

One can eliminate all the preceding lower-count hypotheses quantitatively. Use the same B,I and set M=20/ε. Construct the levels one at a time. Having chosen i=j_r, set

    m_r = ceil(4 I (i+3)/ε),
    j_{r+1} = i + ceil(8 M · 2^((i+2+m_r)/3)/δ³).

Take J=j_I, L≥8I(J+3)/ε, k₀≥J+2 and 2^(k₀/3)≥32·2^J/δ². Then at most εL of the consecutive octaves have witnesses, for *every* finite or infinite B₃ row.

Write S for the witness octaves *inside this window*. For each k∈S we seek, at level i=j_r, another marked octave k′ in the m_r-integer interval

    [k−i−2−m_r, k−i−3].

A witness there gives ≥δ 2^((k−i−2−m_r)/3) old sites, all ≤2^(k−i−2). The normalized old mass in the histogram proof is therefore at least δ 2^(−(i+2+m_r)/3). It suffices that every level r have such a preceding witness. On the chosen small-energy-increment block the definition of j_{r+1} then ensures cost at least M.

To count failures, extend S by empty sites outside the window. If the displayed interval is empty of S, its right endpoint lies in a maximal consecutive S-free gap with at least m_r positions. Since k∈S, it lies among the first i+3 integers after the end of that gap. At most 1+L/m_r such gaps can occur: one initial gap can extend past the window, while all remaining preceding gaps lie entirely inside it. Thus at most (i+3)(1+L/m_r) marks fail at level r. Over all r this totals at most 3εL/8. Marks passing all levels have total cost ≥M each; diagonal packing gives ≤5(L+J)/M≤εL/2 of them. These estimates imply the assertion. All parameters are chosen in a finite forward recursion; no earlier count must be known.

The bin width can also be measured along T=b·2^k for any common 1≤b<2. The same lower counts and relative widths work, with normalizations T^(1/3). The output diagonal has denominator b·2^ℓ, so its cost is ≤4+1/(b·2^ℓ)≤5 as before. Integrating over b with db/b yields the moving continuous logarithmic-window conclusion in HereditaryCrossShellSpectrumHoles.md, with explicit error for the at most two incomplete boundary octaves and any initial scales below k₀.

In particular one can now compute a window length and minimum scale beyond which the rounded cube-root support and its bounded neighborhoods occupy an arbitrarily small *average fraction* of the cube-root cells. This gives finite quantitative parameters for the earlier zero logarithmic Banach density of that support. In fact the proof applies to arbitrary conjoined short-gap tests and the entire structured family of old-spectrum holes, even after independently choosing a retained subrow at every octave.
