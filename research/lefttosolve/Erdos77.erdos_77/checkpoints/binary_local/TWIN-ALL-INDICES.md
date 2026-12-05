# Growing seed cardinality at all clique indices

The original 7-module/24-audit proof at a52a17c3f74db466ded5e6ca8561677b5605c768 proves the gap for fixed n at clique thresholds 2^m+1 with m≥4n. RamseyTwinAllIndices.lean extends the gap to every k≥2 with (8n)^4≤k−1 and permits the seed cardinality n to grow. The construction may color and refine each twin tree adaptively under the same global cap definition as the original theorem.

Write m=floor(log_2(k−1)). The construction has at most n(k−1)^2 leaves, whereas the lexicographic five-cycle power gives 5^m<R(k) and k−1<2^(m+1). For integers b,d with 2^b 4^d≤5^d, direct grouping into blocks of d indices gives 2^(b floor(m/d))4^m≤5^m. Consequently 4n<2^(b floor(m/d)) suffices. The choice (b,d)=(1,4) gives the fourth-power bound. Taking (8,25) is also valid by the elementary integer inequality 256·4^25≤5^25. Neither the external first moment nor a statement of the open Ramsey limit is used. Separately, if a construction actually reaches R(k)−1 its seed count must satisfy R(k)≤n(k−1)^2+1.

The all-index extension is awaiting its own 8-module/28-audit check. Its status is distinct from the accepted original dyadic result.
