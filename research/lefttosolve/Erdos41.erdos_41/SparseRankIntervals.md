# Rank intervals with logarithmically large average gaps and polynomially large total excess

Let f be a strictly increasing positive integer B₃ enumeration, indexed from 1, and suppose

    a n³ ≤ f(n) ≤ D n³            for all sufficiently large n,

where 0<a≤D. This is the exact surviving growth regime of the irregular alternative of Erdős 41. There is d=d(a,D)>0 such that for every ε>0 and all sufficiently large X, at least a proportion d of the dyadic N∈[X,X²] contain two ranks N/2≤i<j≤N satisfying

    f(j)−f(i) > c(a,D,ε) (log X) N² (j−i) + N^(3−ε).         (1)

One may take d independent of ε. Consequently the actual value interval [f(i),f(j)] has length greater than N^(3−ε) and contains at most 1+length/(c(log X)N²) values of the sequence. This forces a large total excess and a large average gap for the same pair of ranks. A maximum single-gap bound alone does not imply both conditions for a common pair. The assertion allows irregular sequences with the required sparse intervals, so does not prove H2.

## Common signed capacity for smooth expanded windows

Choose κ=2^(−T) with T≥3 and 2D(2κ)³≤a/4. Write I_N=[κN,N] on a sufficiently large dyadic scale. For L≥1 and δ>0 call this window smooth when every pair of integer ranks u<v in I_N satisfies

    f(v)−f(u) ≤ L N²(v−u)+δN³.

Suppose that

    max(4L N²,2δN³,1) ≤ H ≤ aN³/4.                            (2)

Use i in [κN,5κN/4] and j in [3κN/2,7κN/4]. For large dyadic N there are at least κ²N²/16 such pairs and the i-ranges are disjoint across distinct dyadic N. Each has i<j and

    s=f(i)+f(j) ≤ 2D(2κN)³ ≤ aN³/4.

Let t be the largest rank from j to N with f(t)≤s; it exists and t<N. Set h=floor(H/(2LN²)), so h≥H/(4LN²). We have t+h≤N. Indeed, were N−t<h, smoothness would give

    3aN³/4 ≤ f(N)−s ≤ f(N)−f(t) ≤ L N² h+δN³ ≤ H,

contrary to the upper bound in (2). For every integer 1≤d≤h, f(t+d)>s by maximality and f(t+d)−s≤LN²h+δN³≤H. Therefore every positive pair supplies at least H/(4LN²) choices of k=t+d with i<j<k and −H≤f(i)+f(j)−f(k)<0.

On strictly increasing rows the B₃ condition makes every signed value injective: move the two negative terms of any proposed equality to opposite sides, use equality of unordered positive triple multisets, identify the negative entries because each exceeds its two positive partners, then cancel and use increasing order. The different i-ranges keep rows of different scales distinct. Hence the same real H can lie in (2) for at most 64 L/κ² smooth dyadic windows, using the at most H signed integers. This finite overlap bound needs no continuous profile approximation.

## Frequency and passage to one dyadic rank shell

Let e=min(ε/2,1/2) and δ=X^(−e), take all dyadic N∈[X/κ,X²], and set L=c₀ e log X with c₀>0 sufficiently small depending only on κ. For X large 2δN³≥4L N². On any smooth window take the entire interval [2δN³,aN³/4] in (2). In log H its length is log(a/(8δ))≥e(log X)/2. All these intervals lie in a common log-coordinate interval of length at most (3+e)log X+O_(a,κ)(1). Integrating the bounded overlap proves that at most O_κ(L/e) windows in this band are smooth. There are (log X)/(log 2)−O_κ(1) eligible dyadic ranks, so choosing c₀ sufficiently small leaves at least half of them with a pair violating smoothness on I_N.

Split such a pair's rank interval at any internal boundaries of the T dyadic subwindows comprising I_N. Its total difference is the sum of its subinterval differences, as is its rank length. At least one subinterval within a single [N'/2,N'] has

    f(j)−f(i) > L N²(j−i)+(δ/T)N³.

Here X≤N'≤X², L N²≥L (N')², and for all large X one has δ/T≥X^(−ε)≥(N')^(−ε). Each N' can come from at most T possible expanded dyadic windows. Dividing by T proves (1), for example with d=1/(4T) after allowing the endpoint floors.

## Fixed-slope form

For each fixed L≥1 the same argument on any band of consecutive dyadic exponents gives an upper Banach density bound O_κ(L/log(a/(8δ))) for smooth expanded windows, once 0<δ<a/8 is fixed. Indeed all of their log H intervals in a K-step band lie in an interval of length at most 3K log 2+log(a/(8δ)). In particular one may take δ≥c(a,D)exp(−C(a,D)L) while ensuring that a positive lower Banach density of single dyadic windows contain pairs with the indicated slope excess, decreasing δ by the factor T on passage to the single shell.

The proof is related to the reciprocal-gap and sparse pair-neighborhood counting in [Multiscale.md](Multiscale.md) and directly refines the profile-based test in [NearCubicWindowFrequency.md](NearCubicWindowFrequency.md). Its polynomial interval length is measured in the values of f while the two endpoints both belong to the same stated dyadic rank shell.
