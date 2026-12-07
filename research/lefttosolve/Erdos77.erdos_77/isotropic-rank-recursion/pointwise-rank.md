# A pointwise lower bound in terms of the actual Ramsey order

Let N=R(k,k)−1, and let r be the rank over any field of any arbitrary-diagonal 0/1 off-diagonal fit of any critical graph on N vertices. The uniform recursion in this directory implies

    r ≥ 2 log₂ N − 10k/log₂ k     for every k ≥ 2^24.

The argument also proves the asymptotic bound

    r ≥ 2 log₂ N · [1 − (1+o(1))/log₂ k].

The field and the critical graph may be chosen independently at each k. The finite bound tracks the actual order at each index. It accommodates possible oscillation of the normalized Ramsey roots.

## Explicit constants

The binomial Ramsey bound gives N < 4^k. The claim therefore follows immediately when r>4k. Otherwise put a=floor(log₂ k)≥24 and t=2^floor(a/2). For the finite bound in the main note, D=log₂ t=floor(a/2) and 2(D−1)≥a−3. Also t≤sqrt(k) and R(k,t)≥k. Thus K=(k−1)(R(k,t)−1)≥(k−1)² and (r²+r)/K+2<32. From R(k,t)≤(2k)^t and k<2^(a+1),

    log₂ N ≤ r/2 + (4k+1)/(a−3) + (a+2)·2^(a/2) + a+7.

Indeed the factor 32 covers the sum of both H terms and the exceptional diagonal vertices, and passing from H(r) to H(r+1) costs the indicated half in the first exponent.

For all a≥24 and k≥2^a:
- (4k+1)/(a−3) ≤ (23/5)k/a. On clearing denominators this is 5a ≤ k(3a−69), using 3a−69≥a/8 and k≥40.
- (a+2)·2^(a/2) ≤ k/(6a). It suffices that 6a(a+2)≤2^(a/2). The base a=24 is exact. On incrementing a the ratio of the left sides is (1+1/a)(1+1/(a+2)), decreasing with a, and its value at a=24 is below sqrt(2).
- a+7 ≤ k/(50a). At a=24, 50a(a+7)≤2^a, and the left-side growth ratio is bounded by (25/24)(32/31)<2 thereafter.

Finally log₂(k)/a ≤25/24 and (25/24)(23/5 + 1/6 + 1/50)<5. Inserting the three inequalities and rearranging proves the finite bound.

## Asymptotic coefficient

For the sharper asymptotic coefficient, write L=log₂ k and t=floor(k/L³) for sufficiently large k. Then D=ceil(log₂ t)=L−O(log L), and the binomial Ramsey bound yields log₂ R(k,t)=O(k log L/L³). As above, the case r>4k is already settled. In the other case N satisfies

    2 log₂ N ≤ r[1 + 1/L + O(log L/L²)] + O(k log L/L³ + L).

Erdős's first-moment bound gives log₂ N≥k/2−O(1), so the additive term divided by log₂ N is o(1/L). Inversion yields the displayed coefficient.

## Robust consequence

Let E contain an unordered pair whenever either orientation of an arbitrary matrix disagrees with the original adjacency on that pair. Every independent set of E gives a principal submatrix that fits its induced graph exactly. Thus if all such subgraphs have order at most U, every vertex cover has size at least N−U, any maximal matching has at least (N−U)/2 edges, and Turán's bound gives at least N(N−U)/(2U) erroneous unordered pairs.

For r≤(1−ε)k with fixed ε>0 over arbitrary fields, the field-uniform estimate gives U≤2^[(1−ε+o(1))k/2]≤N^(1−ε+o(1)). Hence E has at least N^(1+ε−o(1)) unordered edges. For every fixed odd characteristic and r=O(k), the [approximate-duality order theorem](https://github.com/tharunekam/math-work/pull/498) gives U≤2^[O_p(k log log k/log k)]=N^o(1). Thus E has at least N^(2−o(1)) edges and a matching covering all but at most N^o(1) vertices. These estimates apply even when the input matrix is asymmetric. The hereditary-to-errors arguments appear separately in [PR 477](https://github.com/tharunekam/math-work/pull/477) and [PR 494](https://github.com/tharunekam/math-work/pull/494).
