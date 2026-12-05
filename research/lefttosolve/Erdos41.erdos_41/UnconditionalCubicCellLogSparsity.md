# Unconditional logarithmic sparsity of the occupied cubic cells

Let A⊂N be any integer B₃ set, allowing repeated summands. No lower bound on A(x) is assumed. For every fixed H≥0 the set

    {k≥1 : some a∈A has |floor(a^(1/3))−k|≤H}

has zero upper logarithmic Banach density. Thus, in every multiplicative rank window whose logarithmic length tends to infinity, the harmonic proportion of starting indices for an empty run of any fixed number of cubic cells tends to one. In physical coordinates, for every fixed M>0 the set of real x≥1 with dist(x,A)≤M x^(2/3) likewise has zero upper logarithmic Banach density with measure dx/x. The same statement holds for integer physical x with harmonic weights.

The convergence is uniform over all finite or infinite B₃ sets as well as over the windows. In particular a different finite input can be chosen adversarially for each window. These conclusions allow positive ordinary density on isolated, bounded-log-width bursts.

## Singularity of stationary physical tangent laws without a lower count bound

Write μ_R=R^(−1/3)∑_{a∈A}δ_(a/R). The elementary B₃ packing bound on each interval gives uniform local boundedness and atomless vague subsequential limits as R→∞. The vague limit set of the μ_R is compact and invariant under both directions of each normalized dilation S_b μ(E)=b^(−1/3)μ(bE). The zero measure is now allowed.

Every such limiting μ retains the signed capacity μ^⊗3{u+v−w∈I}≤2|I| for each bounded open interval I, including when the three coordinates are first restricted to a compact window. In the integer count, a proper signed representation determines the negative vertex and the unordered positive pair; excluded equal-endpoint triples contribute O(R^(2/3)) on bounded windows. This is the same argument as StationaryTangents.md and uses no lower count bound.

For every probability law Π invariant under S_b, the disjoint-shell argument of that note still gives finite critical cross-energy almost surely, for 0<u<v<bu and fixed C:

    ∫_{0≤x,z≤C, u≤y≤v, |x+y−z|<b^(−1)} |x+y−z|^(−1) dμ(x)dμ(y)dμ(z) < ∞.

For completeness, rescale the k-th term b^k μ^⊗3{|x+y−z|<b^(−k), x,z≤C,y∈[u,v]} evaluated at S_b^k μ. It becomes a term with |x+y−z|<1 at the original scale and y∈b^k[u,v]. These y-shells are disjoint, and the signed interval capacity bounds the full sum by 4. Integrate against the invariant law and compare the geometric truncated kernel to 1/|x+y−z|. Countably many rational shells and integer C suffice.

The only positive-mass fact needed to exclude an absolutely continuous component is μ([0,ε])>0 at arbitrarily small ε. It holds almost surely on μ≠0 by inverse recurrence. Indeed almost every sample returns arbitrarily close to itself under positive iterates of S_b^(−1). Choose a compactly supported nonnegative continuous test with positive μ-integral. Along returning times k→∞ its integral against S_b^(−k)μ remains positive. In the original μ these are tests supported in [0,C b^(−k)], giving the required mass.

If μ has a nonzero absolutely continuous part, in some admissible shell it dominates g(y)dy for bounded nonnegative, compactly supported g not identically zero. Its difference density h(s)=∫g(y)g(y+s)dy is continuous with h(0)>0. For every sufficiently small x≥0, integration in y,z near x+y−z=0 then has a positive density there and infinite 1/|x+y−z| integral. Positive μ-mass of such x contradicts the preceding cross-energy. The zero sample is singular as well. Thus every invariant physical tangent law concentrates on singular measures for every B₃ input.

## Thin physical neighborhoods and actual cubic cells

For R large restrict to x∈[R,2R]. The normalized Lebesgue measure of the covered set dist(x,A)≤M x^(2/3) is bounded by that of the union of the intervals

    [a/R−C_M R^(−1/3), a/R+C_M R^(−1/3)]∩[1,2],   a∈A∩[R/2,3R].

The indicator measure of that union is dominated by Lebesgue. Assign each covered point to one of its covering vertices; each assigned mass is at most 2C_M R^(−1/3). Moving it to its center a/R costs O_M(R^(−1/3)) in bounded-Lipschitz distance. The resulting measure is dominated by 2C_M μ_R.

Sample R with dR/R on any [U,V] of diverging log(V/U). Every joint limit of the empirical random μ_R and these interval measures has a stationary μ marginal by translation in log time. Almost surely the other marginal measure sample is dominated by both Lebesgue and 2C_M μ, so it vanishes. The compactly supported covered mass has log mean tending to zero. This argument is uniform over the input: if bad log windows with lengths tending to infinity belonged to different B₃ sets A_j, the laws of their μ_(A_j,R) still have a converging subsequence by the identical local packing bound. An asymptotically negligible bounded range of small R may be removed. Every sample in the support of the limit then satisfies the same signed capacity, by taking converging individual measures with R→∞ even though the underlying sets vary. The invariance, inverse recurrence and energy proof apply to this law unchanged, contradicting the bad-window assumption. By integrating x/R∈[1,2] first and interchanging x,R, this shell statement gives zero upper logarithmic Banach density of the original physical covered set. Integer physical samples follow by thickening each such integer into a unit interval and increasing M by a fixed constant. All boundary errors have bounded log mass.

If floor(a^(1/3)) lies within H of k, every x∈[k³,(k+1)³) satisfies |x−a|≤C_H x^(2/3) for k large. Its logarithmic measure is 3log(1+1/k)=3/k+O(k^(−2)). Summing complete cells gives the integer cube-root assertion. It also follows that the count of occupied cells up to T is o(T) along some unbounded subsequence: a positive eventual lower ordinary density would give positive lower logarithmic density by summation by parts.

## Particle-weighted consequence for a hypothetical counterexample

Write n_k=|A∩[k³,(k+1)³)|. For every fixed L, ∑_{k=U}^V n_k 1_(n_k≤L)/k=o(log(V/U)) uniformly over diverging log windows, since each occupied cell contributes at most L. Under a positive lower cubic density assumption, m(T)=∑_{k≤T}n_k is between cT and CT eventually. Summation by parts gives ∑_{k=U}^V n_k/k≥c log(V/U)−O(1). Hence the whole nonvanishing harmonic particle mass is carried by cells with arbitrarily large multiplicity. In the equivalent harmonic sample along the increasing enumeration a_i, the multiplicity of its own cubic cell tends to infinity in upper-log-Banach density (i and floor(a_i^(1/3)) are comparable and log-window endpoint changes are bounded).

This does not bound how much mass such rare cells can carry. It gives an unconditional empty-cell theorem and a necessary multiplicity concentration law for a hypothetical positive-lower-density candidate, without asserting the unrestricted Erdős conclusion.
