# Equivalent square-root counting tests for the unrestricted integer problem

For an infinite ordinary B₃ set A⊂ℕ let a(X)=|A∩[0,X]|, Δ its positive differences and r_B(t)=#{(x,y)∈B²:x−y=t}. The following three statements about this individual A are equivalent.

1. liminf a(X)/X^(1/3)>0.
2. There is U⊂A+A with liminf |U∩[0,X]|/√X>0 and a fixed finite bound g on r_U(t) for every t∈Δ.
3. There is V⊂Δ with a fixed finite bound g on r_V(t) for every t∈Δ, such that its gaps *realized within the physical prefix* have positive lower square-root density:

       liminf_X #{a−b∈V : a,b∈A∩[0,X], a>b}/√X >0.

In both existential tests g can be fixed in advance to 1. Furthermore the witnesses can simultaneously satisfy all of JointGapAndPairSumReadouts.md, including global logarithmic difference bounds and positive lower density of their four sumsets. The negation of either test, for every infinite B₃ input, is precisely the original zero-liminf assertion. Replacing prefix-realized gaps in (3) by arbitrary small positive gaps would lose the justified reverse implication.

## The elementary reverse inequalities

On a physical prefix F of n sites use two copies of its sites to form a bipartite graph. In the sum case pick a single ordered representation for each selected label ≤X, storing it as one edge. Nonnegativity puts both summands in F=A∩[0,X]. In the difference case use the unique ordered endpoint pair for each prefix-realized selected gap. Any two heads have at most g common tails: the labels on their two edges differ by the fixed displacement of the heads, and different tails give different ordered label pairs, in either the sum or difference convention. Every nonzero displacement of two heads is native up to sign.

Writing d_z for the number of heads adjacent to tail z and e for the edge count, we get ∑d_z(d_z−1)≤g n(n−1). Thus

    e² ≤ n∑d_z² ≤ n[e+g n(n−1)] ≤ (g+1)n³,

since e≤n². If e≥c√X on every large prefix, this gives a(X)≥(c²/(g+1))^(1/3)X^(1/3) there. This proves both converse implications.

## Forward, with constants even on irregular rows

For U use the pair-sum extraction on every dyadic rank block; it has at least c M^(3/2) labels from that block and native multiplicity 1 on the entire union, independently of the original row's growth. The same holds for prefix-realized V at every rank using the deterministic part of the construction: use lower and upper disjoint pools in each dyadic block and include all edges of the finite affine C₄-free graph as positive directed gaps. All low and high pools are globally disjoint. A native difference between two directed gaps forces a shared head or a shared tail. The old displacement identifies the two opposite endpoints and the orientation is fixed by their pool. The common-neighbor rule then gives multiplicity 1. The native-free sum condition (V+V)∩Δ=∅ holds automatically. Previous complete dyadic blocks have rank comparable to the current rank. For these individual witnesses and all sufficiently large prefix sizes,

    c a(X/2)^(3/2) ≤ |U∩[0,X]| ≤ √2 a(X)^(3/2),
    c a(X)^(3/2) ≤ #{prefix-realized V gaps} ≤ √2 a(X)^(3/2).

In the first lower bound all chosen positive pair sums lie below X when both input sites lie below X/2. Passing to lower limits proves the forward implications for arbitrary input growth. When this lower limit is positive, the stronger joint witnesses follow by the equivalent uniform cubic rank estimate and the joint extraction. The zero case of the ordinary original real quotient is equivalent to failure of both tests since all counts are nonnegative.

## The logarithmic threshold in an unrestricted square-root sequence

Here is a separate example explaining why the native embedding information in these tests matters. There exists an infinite set T of positive integers with |T∩[0,X]| comparable to √X and

    r_T(t) ≤ C log(2+|t|)     for all t≠0.

It can also be chosen sum-free with r_T(t)=0 for every t∈T. This does not supply the required B₃ host.

For dyadic M=2^j≥8 choose one independent uniform integer in the middle half of each of the M consecutive length-M bins within [M²,2M²). The successive block sizes give the square-root count for every outcome. Distinct selected sites in a block have separation ≥M/2. Across blocks with larger scale M the separation is ≥M²/2, hence for a fixed t only finitely many bins participate.

Consider t>0. Within a block each bin can meet at most two other bins after translating its middle interval by t, and each specified equality has probability ≤2/M. Thus the sum of all candidate-pair probabilities in one block is O(1). An actually contributing block must satisfy M≤2t and M²≥t, so these sums total O(log(2+t)). Across blocks of scales m<M, each earlier bin has at most two possible larger partners, and its individual equality probability is at most 2/M. Summing O(m/M) over smaller dyadic m gives O(1) at each larger scale. For cross-block differences t∈[M²/2,2M²], there are only O(1) such larger scales. Therefore all candidate equality probabilities for t sum to Λ_t≤C log(2+t).

In a random realization each occupied site is incident to at most two pairs with the same positive displacement. If r_T(t)≥3k, a greedy matching has at least k successful pairs with disjoint bins. Those k events are independent for each specified matching, so the union bound gives P(r_T(t)≥3k)≤Λ_t^k/k!. With k a sufficiently large multiple of log(2+t), the failure probabilities are summable in t. Almost surely all but finitely many shifts satisfy the bound, and each finite exception has finite multiplicity. Finally replace T by 5T+1 if the sum-free and zero-own-offset conclusions are desired. The lower square-root count and logarithmic bound survive.

For any square-root-dense sequence with the stated uniform logarithmic upper bound, the short-bin Cauchy argument used in the pair-sum extraction forces r_T(t)≥c log H for a positive fraction of 1≤t≤H, provided its rank shells contain comparable mass in O(M²) physical intervals. The constructed middle-bin sequence has that property directly. Thus a strictly sublogarithmic bound would be an essential strengthening. The unrestricted Erdős problem asks about the extra relation of these witnesses to the actual additive geometry of a B₃ set.
