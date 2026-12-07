# A pointwise bound from outgoing-degree deviations

In an n-vertex oriented template write N=n−1, d_i for outdegree, a_i for indegree and b_i=N−d_i−a_i for blank degree. Ordinary triples, holes and directed forks partition all triples. Write p_i and h_i for incident ordinary triples and holes.

Choose any integer t, and put u_i=d_i−t, ε_i=u_i(u_i−1)/2, U=Σu_i and k=Σε_i. Every integer w satisfies −w≤ε(w) and w≤1+ε(w) by the sign of a product of consecutive integers. Let r_i be the sum of u_j over the incoming neighbours of i. Apply the first bound on these a_i vertices, and the second on the other N−a_i vertices distinct from i. Adding gives 2r_i≥U−u_i−(N−a_i)−k+ε_i.

The number of forks incident with i equals C(d_i,2)+Σ_{j→i}(d_j−1). Thus p_i+h_i=C(N,2)−C(t,2)−t u_i−ε_i−(t−1)a_i−r_i. Substitution gives

2(p_i+h_i)+3ε_i ≤ (N−t)²+N−U+k+(2t−1)b_i.

For n=19,t=6, U=A−114. A daughter of at most 108 arcs gives a_i≥U−u_i, hence 2(p_i+h_i)+3ε_i≤294−12U+k. The fork partition and F19=E−H≤536 yield k≤969−E−285−6U−(E−536).

At E573/A125 this forces p_i≤85 whenever the corresponding eighteen-deletion has at most 108 arcs. At E573/A126 it forces p_i≤76 under the same condition. An E485 or E486 daughter has at most 108 arcs and would require p_i=88 or 87. This excludes both strata in both cases, so every ordinary degree is at least 89. The established unrestricted E574 all-deletion bound gives minimum ordinary degree 90 there. The five per-vertex blank-degree floors and their derivation are in receipt.json.

Run `node verify.js`. It checks the local formula on every incoming subset of each vertex of all 3–5 point degree vectors and all listed tangent shifts (23,546 combinations), then recomputes the five integer conclusions. The signed19 ceiling and the E485/E486 arc threshold are recorded in the prerequisites of 3af5f2334db22bdc698ee3563ecb1cbb816ea913. NineteenDeletionTangents.lean isolates the finite-list summation and order-19 scalar formulas.
