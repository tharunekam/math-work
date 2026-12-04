# Exact realization of difference labels from endpoint incidence

Let a simple complete graph on k≥2 vertices have one oriented edge for each unordered pair. Give those edges distinct integer labels d_e in [1,N−1]. Write B for its signed incidence matrix, with −1 at the tail and +1 at the head, and put K=BᵀB. Then the labels occur as the positive differences of k Sidon marks in [1,N], with precisely the assigned endpoints and orientations, if and only if

$$
\lVert Bd\rVert_2^2=k\sum_e d_e^2.
$$

This is an exact test on one labeled graph. It also gives a linear reconstruction of the coordinates.

For an arbitrary orientation, BBᵀ=kI−11ᵀ and the columns of B sum to zero. Thus P=K/k is an orthogonal projection. The displayed equality is equivalent to d=Pd, or Kd=kd. If the equality holds, put x=Bd/k. Then Bᵀx=d. Every oriented edge joins a smaller coordinate to a larger one by exactly its positive integer label. In particular the orientation has no directed cycle. Subtract the least coordinate and add one. All resulting values are integers because the graph is complete and every pair of different coordinates has integer difference. Their span is the largest label. Hence the translated coordinates are distinct marks of [1,N], and the injective edge labels make every positive difference unique. This is precisely the Sidon property, including the exclusion of three-term arithmetic progressions.

Conversely, for a realization with coordinates x, orienting each edge upwards gives d=Bᵀx. The complete-graph identity yields Kd=kBᵀx=kd. In fact (Bd)_i=kx_i−∑_j x_j, so one recovers the actual ruler up to translation.

With extra columns for absent labels set to zero, the row condition becomes
$$
\sum_e e K_{de}=k d P_d,
$$
where P_d is the zero-or-one indicator for a realized difference. This identity couples the physical lengths to the endpoint data in addition to K²=kK. The latter and the diagonal 2P alone survive arbitrary edge relabeling. For example, orient the three edges of a triangle in vertex order. Labels (1,3,2) on edges (12,13,23) are realized by marks 0,1,3. Interchanging the first two labels breaks the reconstruction condition while the projection matrix and its diagonal still obey the same structural identities in the relabeled coordinates.

For real edge data the residual has an exact scale:
$$
k\sum_e d_e^2-\lVert Bd\rVert^2 = k\lVert d-Pd\rVert^2.
$$
Thus an approximate identity gives a quantitative distance to compatible edge data. The integer equality is essential for an exact ruler. Establishing a positive lower bound on the residual for every assignment at a forbidden cardinality would give an upper bound for actual sets. No such uniform lower bound at the Erdős 30 scale is established here.
