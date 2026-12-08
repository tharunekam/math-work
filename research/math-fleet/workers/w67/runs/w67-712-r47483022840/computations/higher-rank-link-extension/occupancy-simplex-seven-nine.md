# Simplex repeated-fibre occupancy covers, ranks seven to nine

For each rank r=q, set k=q+1. Partition physical vertices into q equally sized fibres. The literal replay supplies a set M of nonnegative integer q-vectors summing to r, closed under cyclic rotation. Declare an r-set missing iff its vector of fibre occupancies lies in M. Every (q+1)-set has occupancy b of total k; the replay proves for every labelled b that some positive coordinate i has b-e_i in M. Deleting one physical vertex in that fibre gives a missing r-subset. Thus the complement is K_k^r-free for every fibre size, not only at the limit. For balanced fibres of size N, the missing count is sum over a in M of product binom(N,a_i), so the limiting missing fraction is C/q^r where C=sum over a in M of r!/product a_i!. Nondivisible vertex counts are handled by almost equal fibres or subsequences and the standard monotone extremal density limit.

| rank | k | C | exact lower bound | C/q |
|---|---|---|---|---|
|7|8|232610|84419/117649|33230|
|8|9|4256256|24455/32768|532032|
|9|10|96975765|10757212/14348907|10775085|

The standard join of disjoint blocks includes all mixed r-sets. A clique then has size at most the sum of individual capacities. For each displayed rank r and q=r, this gives d(k,r) >= 1-(C/q)/(k-1)^(r-1) whenever q divides k-1. More generally for any finite set of compatible rank-r block capacities c_i with missing fractions p_i, optimal block weights proportional to p_i^(-1/(r-1)) yield the missing fraction (sum p_i^(-1/(r-1)))^(-(r-1)). The proof follows from the derivative of the strictly convex polynomial sum p_i x_i^r. No claim of global or literature optimality.

Discovery: twelve deterministic perturbed weighted greedy covers of the cyclic orbit incidence per rank, then redundant orbit deletion. Independent literal replay does not use the search: it checks every labelled b, every deletion coordinate, and every rank occupancy mass. Exact integers within JavaScript's safe range. Run node occupancy-simplex-seven-nine.js. Mathematical lower certificates only, no Lean verdict or exact registered root.
