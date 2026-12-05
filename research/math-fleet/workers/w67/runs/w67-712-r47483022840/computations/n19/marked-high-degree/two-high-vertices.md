# Two high vertices in a hypothetical 574-edge example on 19 vertices

Assume a tetrahedron-free 3-graph on 19 vertices has 574 edges, exactly 17 vertices of degree 90, and double deletion of any two degree-90 vertices leaves at most 404 edges. Call the two other vertices h and k, and write F for the induced family on the remaining 17 vertices. Let R be the set of the s low vertices v with {h,k,v} an edge. Let P and Q be the link graphs of h and k restricted to the 17 low vertices.

The total degree is 1,722, so h and k have degree sum 192. Therefore |P|+|Q| = 192−2s and |F| = 382+s. Every pair within R is present in at most one of P and Q, since both memberships would give a tetrahedron with h and k. Across all 136 low pairs this gives

    192−2s ≤ 272−binom(s,2).

In particular s≤15. If s=15, the maximum membership total is 167 and the actual total is 162. Complete five missing pair-colour incidences so that every pair in R has one colour and every other pair has both. For a low triple meeting the two-vertex complement of R, at least two of its pairs have both colours. The third has at least one, so some colour contains a triangle on the triple. If the triple belongs to F, it was triangle-free in each original link, since it would otherwise form a tetrahedron with h or k. It therefore contains one of the five restored incidences. Each restored pair belongs to at most 15 low triples. Thus |F| ≤ ex(15,K₄³) + 75. Using the finite upper bound 275 gives |F|≤350, in contradiction to |F|=397. This excludes s=15 under the stated finite input.

There is also a constraint on multiplicities of near-extremal double deletions. The deletion of two low vertices a,b has 394+c(a,b) edges, where c(a,b) is their codegree in the entire 19-vertex family. Put δ(a,b)=10−c(a,b)≥0. Summing all low pairs gives

    Σ δ(a,b) = 1,360 − 3|F| − |P| − |Q| = 22−s.

Consequently at least 114+s low pairs have an exact 404-edge double deletion. All these conclusions concern this degree profile. The alternative 574 has not been eliminated.
