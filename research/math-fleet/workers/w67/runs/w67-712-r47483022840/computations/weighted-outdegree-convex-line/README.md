# Convex consequences of the universal blank-pair theorem

The hypotheses are exactly those in 2e22bf388e486871bf48538a1845c91a5c817db2: the ordinary triples are tetrahedron-free, no directed fork is ordinary, and opposite arcs are disallowed. For k≥4, the order-k theorem says E+Σ_i a(d_i)≤B_k=C(k,3)+k−C(k−1,2)−2, with a(j)=C(j,2)−j+1−[j=0]+[j=k−1].

In an n-point family with n≥k, summing over k-subsets multiplies E by C(n−3,k−3). The contribution of a point of outdegree d is
W(d)=C(d,2)C(n−3,k−3)−dC(n−2,k−2)+C(n−1,k−1)−C(n−1−d,k−1)+C(d,k−1).
Count selected destination pairs, selected destinations, and contributions from zero and full selected rows to get this formula. Pascal's identity gives Δ²W(d)=C(n−3,k−3)−C(n−3−d,k−3)+C(d,k−3)≥0 for 0≤d≤n−3. Hence for any integer 0≤t≤n−2 the inequality W(d)≥W(t)+(d−t)ΔW(t) holds for every 0≤d≤n−1. One universal linear bound follows:
C(n−3,k−3)E+ΔW(t) A ≤ C(n,k)B_k+n(tΔW(t)−W(t)).
Examples at k=9 include 1001E+2900A≤697170 on 17 vertices, and 728E+2630A≤748239 on 19.

For an arbitrary finite weighted template, sample k colours independently with replacement, assigning repeated colours their usual blowup triples. Let P be the ordinary probability of an ordered three-draw in this blowup, and r_i be the total weight of outgoing neighbours of colour i. Conditional on the source colour i, each of the other k−1 draws independently lands in its outgoing neighbourhood with probability r_i. The expected source weight is therefore
f_k(r_i)=C(k−1,2)r_i²−(k−1)r_i+1−(1−r_i)^{k−1}+r_i^{k−1}.
The expected number of ordinary triples is C(k,3)P. Writing r=Σ_i w_i r_i, the lower bound Σ_i w_i f_k(r_i)≥f_k(r) follows from
f''_k(x)=(k−1)(k−2)[1−(1−x)^{k−3}+x^{k−3}]≥0 on [0,1]. Thus C(k,3)P+k f_k(r)≤B_k. Also f'_k(0)=0, so f_k is nondecreasing.

For k=10 we have B_k=92. An upper bound P≤5/9 follows as soon as 15 f_10(r)≥38. The increasing polynomial crosses this level strictly between 367210/1000000 and 367211/1000000. In particular the full five-ninths upper bound holds for every template with r≥367211/1000000. This is an extra sufficient condition, not the general weighted theorem. Equality at the two endpoint rational tests is excluded by the exact signed integer values in receipt.json. Run `node verify.js`.