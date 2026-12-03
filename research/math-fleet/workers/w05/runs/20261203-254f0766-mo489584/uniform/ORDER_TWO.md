# The tail maximum cannot be one or two

Paper argument, 2026-12-03. This uses only the already established bound of two on the multiplicity of any fixed positive denomination difference. It leaves tail rank at least three open.

Write A(x)=|S∩[1,x]|. First, A(x)(A(x)−1)≤4(x−1) by counting ordered pairs in increasing order and then counting their differences. In particular A(L²)≤2L+1 for integer L≥1.

I claim liminf A(x)/sqrt(x)=0. Suppose instead A(x)≥c sqrt(x) for every sufficiently large integer x and some c>0. Fix a large positive integer L and partition [1,L²] into L consecutive intervals of length L. Let b_i count S in interval i, 1≤i≤L, and T_i=b_1+…+b_i=A(iL). All same-interval pairs have positive difference at most L−1; across all intervals there are at most 2(L−1) such pairs. Therefore

    sum_i b_i² = 2 sum_i binom(b_i,2) + A(L²) ≤ 6L+1.

Partial summation gives

    sum_{i=1}^L b_i/sqrt(i)
      = T_L/sqrt(L) + sum_{i=1}^{L−1} T_i (1/sqrt(i)−1/sqrt(i+1))
      ≥ c sqrt(L) sum_{i=1}^{L−1} [1−sqrt(i/(i+1))]
      ≥ (c/2) sqrt(L) sum_{i=1}^{L−1} 1/(i+1).

The last inequality follows from 1−sqrt(1−v)=v/(1+sqrt(1−v))≥v/2 with v=1/(i+1). In contrast, Cauchy–Schwarz bounds the same weighted sum above by sqrt((6L+1) sum_{i=1}^L 1/i). The lower bound grows faster by a factor on the order of sqrt(log L), a contradiction.

If f(n)≤2 for all sufficiently large n, then all but finitely many integers belong to S or S+S. Consequently x−O(1)≤A(x)+A(x)(A(x)+1)/2 for every x. This contradicts the vanishing liminf just proved. Thus when f is bounded, its eventual limsup H is at least 3.

Neither this argument nor the weaker estimate A(x)=O(sqrt x) excludes bases whose minimal order is three or higher.
