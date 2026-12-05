# Neighborhood supports in a maximum independent set

Let S be a maximum independent set of size a in a triangle-free graph. For v outside S, define its support P(v)=N(v)∩S. Every support is nonempty. For any independent set X outside S one has |X|≤|⋃_{v∈X}P(v)|: otherwise remove this union from S and insert X to get a larger independent set. This is a useful strengthening of merely bounding degrees.

For each u∈S, the neighborhood N(u) is independent. Applying the exchange inequality to each of its subsets shows that the bipartite graph from N(u) to S, with v linked to each member of P(v), has a matching covering N(u) by Hall's theorem.

Let m_i count vertices with support {i} and m_ij count those with support {i,j}. Then m_i≤1 and m_ij≤2. For fixed i, take all outside vertices with supports {i} or {i,j} as j ranges over all occupied two-element supports at i. They are independent since they share neighbor i. Their support union has at most 1+|{j:m_ij>0}| elements. Therefore

    m_i + Σ_{j: m_ij>0}(m_ij−1) ≤ 1.

Doubled two-element supports form a matching on S disjoint from the occupied singleton supports. Moreover a doubled pair ij cannot lie on a triangle of occupied pairs ij,jℓ,ℓi. Four corresponding outside vertices would be independent, since every two of their supports intersect, and they could replace only three elements of S. In particular the number of vertices with two-element support is at most choose(a,2)+floor(a/2).

For a t-subset T⊂S, write U_T={v outside S : P(v)⊆T}. The graph induced on T∪U_T is triangle-free with independence number at most t, by the same replacement argument with S outside T fixed. Choosing T uniformly yields the exact inequality

    Σ_{v outside S} choose(t,|P(v)|)/choose(a,|P(v)|) ≤ R(3,t+1)−1−t

for 1≤t≤a, with a zero numerator when |P(v)|>t. The remaining question is whether simultaneous exchange restrictions for different choices of S constrain enough higher-order supports in deletion-critical counterexamples. These finite bounds do not currently imply the required asymptotic constant.
