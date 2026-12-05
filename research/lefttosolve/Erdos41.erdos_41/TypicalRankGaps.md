# Almost all ranks are locally flat on almost all dyadic scales

Suppose an increasing enumeration of a positive integer B₃ set satisfies a n³ ≤ f(n) ≤ D n³ for every sufficiently large n, with 0<a≤D. This is the remaining positive-liminf alternative in Erdős 41. For a dyadic N let I_N contain the ranks N/2≤i<N, and prescribe any sequence of positive integers r_N with r_N/N→0. Put

    V_N(i,m) = (f(i+m)−f(i))/(m N²),     1≤m≤min(r_N,N−i).

For each λ,η>0 the set of exponents k, N=2^k, for which

    #{i∈I_N : some admissible m has V_N(i,m)>λ} > η |I_N|

has upper Banach density zero. Thus the proportion tends to zero in upper Banach density, simultaneously over every length up to the prescribed sublinear cutoff. Upper Banach density zero means the supremum over starting exponents of the proportion in a consecutive block of length J tends to zero as J tends to infinity.

At the same scales almost all of the value-span is contributed by the exceptional large increments. Quantitatively, for every fixed K, every tolerance ε>0 and all but a set of exponents of upper Banach density zero,

    sup_{1≤m≤r_N} (1/N) Σ_{i∈I_N, i+m≤N, V_N(i,m)≤K} V_N(i,m) < ε.

The unrestricted first moments (with the same normalization) are bounded above and bounded away from zero uniformly in m and N. For each p>1 and each M<∞ the exponents at which

    inf_{1≤m≤r_N} (1/N) Σ_{i∈I_N, i+m≤N} V_N(i,m)^p ≤ M

have upper Banach density zero. In particular this applies to individual adjacent gaps (m=1). Along almost every logarithmic scale, almost all adjacent gaps are small compared to N² while the gaps much larger than any prescribed multiple of N² account for nearly all of f(N)−f(N/2). No rate is asserted as this multiple increases with N.

## Finite interval cover and maximal inequality

Work with the normalized value coordinates g_i=f(i)/N³. Suppose all but b indices of I_N lie in a union of s disjoint intervals of total length w in these coordinates. Count f(N) separately as an endpoint if necessary. The ranks in each interval form one contiguous block. Discard its last r_N ranks. This discards at most b+s r_N ranks from I_N. For every remaining starting rank all admissible later endpoints up to r_N stay in that same interval. Define d_i=g_{i+1}−g_i for edges whose two endpoint values belong to the same chosen interval, and zero otherwise. Then Σd_i≤w by telescoping separately in each interval.

If a remaining i has V_N(i,m)>λ, choose a witness m. The sum of the d_j on [i,i+m) is greater than λ m/N. Greedily choose the least bad starting index still uncovered and remove all other bad indices in its witness interval. Later witness intervals are disjoint from earlier ones. The number of bad starting ranks covered in an interval is at most its length m, so altogether at most wN/λ additional bad ranks occur. Thus the finite bound is

    #bad ≤ b+s r_N+wN/λ.

The inequality involves each rank's maximum over all admissible m, with no extra factor depending on the number of lengths.

## Applying stationary tangent singularity

Let ν_N=N^(-1)Σ_{x∈A}δ_(x/N³). Then ν_(2N)=S ν_N for the dilation S of base 8 in [StationaryTangents.md](StationaryTangents.md). All rank values for i∈I_N lie in one fixed compact J⊂(0,∞), for example [a/16,2D] for large N. Along any subsequence ν_N→μ with singular μ, and for any δ>0, choose a finite union U of bounded open intervals of total length less than δ such that μ(J outside U)<δ. Indeed μ restricted to J is carried by a Lebesgue-null Borel set; retain a compact subset losing less than δ mass and pass to a finite open interval cover of that compact set. Merge overlapping intervals. Since J outside U is compact, the upper bound for vague convergence gives ν_N(J outside U)<2δ eventually along the subsequence. Thus one may take b≤2δN and w≤δ in the finite estimate. The number s of intervals is fixed along this subsequence, so s r_N/N→0. Sending δ to zero proves that the bad-rank fraction tends to zero along every subsequence approaching a singular tangent.

For completeness, the passage to upper Banach density uses the full invariant-law conclusion of StationaryTangents.md. If bad exponents have positive upper Banach density, take consecutive blocks of lengths tending to infinity with bad fractions bounded away from zero. In the compact closure of the dyadic orbit, along a subsequence their orbit empirical probabilities converge to an invariant law Π; telescoping at the two endpoints gives invariance. The finite weighted measures obtained by retaining just the bad exponents converge along a further subsequence to a positive-mass measure Γ≤Π. Finite initial exponents contribute zero in the limit, so Π is supported on the tangent set and Γ is supported on cluster points of bad exponents tending to infinity. The preceding paragraph shows all such cluster points are nonsingular. The cited stationary theorem gives singularity for Π-almost every tangent, a contradiction. This proves the first assertion even for arbitrarily positioned long blocks of exponents.

## Moment separation

The truncated first moment is bounded by λ/2 + Kη/2 whenever at most η|I_N| ranks are bad for the fixed λ. Send λ,η sufficiently small for the prescribed ε.

Write Δ_j=f(j+1)−f(j). For every admissible length m, the unnormalized sum of f(i+m)−f(i) over valid starts counts each Δ_j at most m times. For r_N≤N/8 and fixed central ranks ceil(5N/8)≤j<floor(7N/8), it counts each Δ_j exactly m times. The span between these two central endpoint ranks is at least c N³ for an absolute c>0: the interval contains at least N/5 points for large N, all their unordered triples with repetitions have distinct sums in an integer interval of length at most three times that span. This implies the first moment with normalization 1/N lies in [c,D] for all large N uniformly over lengths.

In the p-th moment, terms with V_N(i,m)>K contribute at least K^(p−1) times the first moment of those terms. Outside a zero-upper-Banach-density family this first moment is uniformly at least c/2, by the truncated statement. Choose K so K^(p−1)c/2>M. For m=1 the full first moment equals exactly (f(N)−f(N/2))/N³, which gives the assertion about the fraction of the actual value-span.

The result complements [SparseRankIntervals.md](SparseRankIntervals.md), where some much steeper long intervals must occur on a positive fraction of scales. Both conclusions can hold for a sparse set of large jumps inside a single shell. The argument uses the proved measure-theoretic restriction in StationaryTangents.md, with no formal Lean implementation of that restriction or resolution of the unrestricted root.

## The dual statement at ordinary integer cutoffs

Here the starting objects are integer *value* cutoffs, not ranks of elements of A. For every integer B₃ set A, put C(x)=#(A∩[1,x]), fix B>1 and prescribe positive integer caps R_T=o(T) at dyadic T=2^k. For 1≤H≤R_T set

    Y_T(x,H) = T^(2/3) [C(x+H)−C(x)]/H,   T≤x<BT.

For every λ,η>0 the set of k for which more than ηT integer starts x have some such H with Y_T(x,H)>λ has upper Banach density zero. This conclusion does not require a positive lower counting quotient, by [UnconditionalStationaryTangents.md](UnconditionalStationaryTangents.md).

In fact along any subsequence approaching a singular tangent μ, choose on [1,B+1] a finite union of s intervals of total length <δ containing all but <δ of the limiting mass. As in the first proof, the actual number of remaining A-points on [T,(B+1)T] is <2δT^(1/3) eventually. The starts whose forward cap interval meets the chosen union number at most δT+s(R_T+3). For all other bad starts choose a witnessing H and greedily retain the least uncovered start x, removing all bad starts in [x,x+H). The counting windows (x,x+H] of the retained choices are pairwise disjoint, each with more than λH/T^(2/3) residual points. They cover at most 2δT/λ bad starts in all. Send δ to zero and apply the same empirical invariant-law argument; every typical tangent, including the zero measure, is singular. This proves the uniform maximum estimate.

For the exact normalized cutoff u(x)=C(x)/x^(1/3) it follows that, outside the same type of exceptional family, almost all x obey to any prescribed accuracy, simultaneously up to R_T,

    [u(x+H)−u(x)]/(H/x) = −u(x)/3 + o(1).

Precisely the upper Banach density of shells having more than ηT starts violating the identity by more than λ tends to zero (indeed it is zero for each λ,η). The numerator's count-increase term after division is at most B^(2/3)Y_T(x,H). Its denominator-change term is u(x)[(1+H/x)^(−1/3)−1]/(H/x), uniformly −u(x)/3+O_B(R_T/T) by the finite triple upper bound. Thus the displayed local decay describes the ordinary cutoffs of every B₃ set, even though in a positive-liminf example the mean quotient remains bounded below.

If C(x)≥c x^(1/3) eventually, choose B large enough that [2T,(B−1)T] contains at least c₁T^(1/3) points for all large T, using the universal upper bound at 2T. Each such point belongs to exactly H of the windows based at T≤x<BT, for every H≤R_T and large T. Each point in [T,(B+1)T] belongs to at most H. Therefore (1/T)Σ_x Y_T(x,H) lies between two positive constants, uniformly for every H. The truncated first moments with Y_T≤K tend to zero in upper Banach density for every fixed K, uniformly in H, by the maximum estimate. Exactly as for the rank gaps, for any p>1 the p-th moments diverge in upper Banach density uniformly in H. The rare starting sites carrying these increments account for nearly all the local A-count, while almost all ordinary sites have much smaller local counts.
