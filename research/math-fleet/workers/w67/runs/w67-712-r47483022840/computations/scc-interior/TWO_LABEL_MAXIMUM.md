# Singleton pair charges and a maximum row carried by two signatures

Let \(s_i\) denote the B singleton with marked A predecessor \(A_i\), \(a_i=p_{A_i}>0\), \(K=3Z_B/4\), \(r_v=(1-U_v)_+\). For every pair of present singleton vertices with \(s_i s_j>K\), the square on them and \(A_i,A_j\) requires a selected face with A endpoints, as in ACTIVE_COUNT_CAPACITY.md. Choose exactly one such face in the square. Orient the unordered edge \(ij\) as \(i\to j\) when its chosen middle is the B singleton i. These choices give
\[
 \sum_{j:i\to j}a_j
 \le {3\over4}r_{A_i}-{3r_{B_i}^{\,2}\over8a_i}
 \le {3\over4}(1-s_i).
\tag{1}
\]
The singleton property is essential here. Only \(A_i\) contributes a positive residual to \(I_{B_i}\), and \(\widehat m_{B_i}=(6a_i r_{A_i}-3r_{B_i}^2)/8\). The distinct chosen faces for this middle consume \(a_i a_j\) each. Cancel \(a_i>0\); the outgoing budget of \(A_i\) includes the singleton mass \(s_i\). Equation (1) is necessary for any selected family, regardless of the total numbers of active and inactive vertices.

For a clique H of such pairs, the induced orientation is a tournament. Summing (1) and separately multiplying by \(a_i\) before summing gives
\[
 \sum_{\{i,j\}\subset H}\min(a_i,a_j)\le{3\over4}\sum_{i\in H}(1-s_i),\qquad
 \sum_{\{i,j\}\subset H}a_i a_j\le {3\over4} Z_{A,H}.
\]
The latter right side can be reduced by \((3/8)\sum_{i\in H}r_{B_i}^2\).

## Recipients carried by two marked A rows

Suppose the outgoing neighborhood of some row contains a subset of mass above \(27/16\) whose entire nonempty predecessor signatures lie inside \(\{i,j\}\). In particular the result applies to a maximum outgoing row when all its recipients have this property. The doubleton signature cannot be present: if it weighs d, row capacities give \(s_i+d,s_j+d\le1\), and singleton products satisfy \(s_i s_j\le K\) whenever both singletons are present by the disjoint-signature curvature. Thus \(s_i+s_j+d\le1+\min(s_i,s_j)\le3/2\), including absent singleton labels as zero.

Consequently the two singleton vertices are both recipients and their weights \(x\le y\) satisfy \(x+y>27/16\). Both are above \(11/16\), so both are marked B vertices by SINGLETON_RESIDUAL.md. Their product is above K and \(8x\le 3E_{ij}\). If there are exactly three marked B vertices, let c be the third such weight. It must distinguish i,j: otherwise \(E_{ij}=x+y\) would force \(x\le3y/5\le3/5\). The third vertex must be outgoing from the A row owning x. If it were outgoing from the A row owning y, its weight and y would share a row of capacity one, giving \(E_{ij}\le1+x\) and \(x\le3/5\). We get \(E_{ij}=x+y+c\le1+y\); hence \(8x\le3(1+y)\) and \(y>21/22\).

The selected middle cannot be y, since every selected A-pair middle weighs at most \(3E_{ij}/8\le3/4\). Write x's row as \(A_i\), y's as \(A_j\). Then (1) and \(c\ge5x/3-y\) imply
\[
 a_j\le(3/4)(1-x-c)\le(3/4)(1+y-8x/3)<1/8 .
\]
Also \(r_{A_j}\le1-y<1/22\), so the heavy singleton y satisfies
\[
 I_y=a_j r_{A_j}<1/176,\qquad
 \widehat m_y<3/704,\qquad r_y^2<1/88.
\]
All other marked A vertices receive from both singleton vertices. With three marked B vertices there are only two possible signatures containing both. Distinctness of signatures therefore forces at most four marked A vertices. If an unmarked row sends to both x and y, its own B predecessor signature is exactly the third bit and it is unique among all A vertices. This conclusion isolates one maximum-neighborhood stratum and leaves neighborhoods involving three or more marked predecessor labels unresolved.
