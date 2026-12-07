# Equality of mixed intersections

Write \(M_{uv}=|N_R(u)\cap N_B(v)|\) and \(D=\max M_{uv}\). Equality in the global weighted density bound forces \(M_{uv}=D\) for every distinct ordered pair, because all the off-diagonal weights \(1+d_R(u)+d_B(v)\) are strictly positive. The converse follows by substituting the constant into the exact weighted count.

The reversal identity \(M_{uv}-M_{vu}=d_R(u)-d_R(v)\) forces regularity of the red graph at equality. If its degree is \(d\), the red neighbors of \(u\) split between opposite-colored common neighbors, common red neighbors, and the pole \(v\) itself if \(uv\) is a red edge. Thus each red adjacent pair has \(d-D-1\) common red neighbors, and each nonadjacent pair has \(d-D\). The displayed Lean declarations implement this implication and its converse with their exact integer range.

The Petersen graph \(KG(5,2)\) provides a biased, nontrivial equality example. Use the ten pairs from a five-element set, joining two vertices in red precisely when the pairs are disjoint. A vertex has three red and six blue neighbors. A red edge has no common red neighbor; a blue edge has one. All 90 ordered pairs of distinct vertices have mixed count two. Consequently \(p=1/3\), \(D=2=p(1-p)(N-1)\), and \(N-1=9>4D=8\). The full edge-count and vertex list appear in the adjacent JSON. Equality therefore does not imply equal color degrees. This calculation is compatible with the uniform strict-majority consequence above \(4D\). The general density identity is an intermediate Ramsey argument; it does not resolve the asymptotic root.

