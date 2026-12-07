# A blank-pair inequality at every order and the order-17 hole count

For every admissible oriented template on n≥4 colours, let H be its holes, A its directed pairs, m_j the number of vertices of outdegree j, and Z the blank pairs. Then
```
J_n = H+A+m_0−m_{n−1} ≥ choose(n−1,2)+2,
|Z| ≤ n−3+H+m_0−m_{n−1}.
```
Ordinary triples are tetrahedron-free and contain no fork. Every nonordinary triple is a hole or contains one unique fork. A pair supports at most one arc.

**Proof.** Put L=m₀+m₁. The triples on these L vertices contain no forks. Mark one vertex in each hole contained in the L-set, using at most H vertices. Any four surviving vertices would form an ordinary tetrahedron. Thus L≤H+3. On four vertices, E+2m₃≤3. Without a full outgoing row this follows from the ordinary tetrahedron bound, and a full outgoing row forces the three triples containing its source to be forks. As H=choose(n,3)−E−Σ choose(j,2)m_j, the four-point inequality equals J₄≥5.

For n≥5 sum J over all one-vertex deletions. Holes occur in n−3 deletions and arcs in n−2. A zero row contributes to n−1 local zero rows, and a row of size one becomes zero once. A full row contributes n−1 local full rows; a row of size n−2 contributes one, by deleting its unique non-destination. Consequently
```
sum_v J(V−v) = (n−2)J_n + L−H−m_{n−2}−m_{n−1} ≤ (n−2)J_n+3.
```
Writing t_n=choose(n−1,2)+2 gives n t_(n−1)−3=(n−2)t_n−(n−3). Induction yields (n−2)J_n≥(n−2)t_n−(n−3), so integrality forces J_n≥t_n. Subtracting A from choose(n,2) gives the asserted blank count.

Equivalently, every n-subset obeys E+Σ_j a_j m_j≤choose(n,3)+n−choose(n−1,2)−2, where a₀=a₁=a₂=0 and a_j=choose(j−1,2)+1[j=n−1]. At seven this is E+m₃+3m₄+6m₅+11m₆≤25, and at eight it is E+m₃+3m₄+6m₅+10m₆+16m₇≤41. This gives an analytic proof of the seven-point input in the prior 28-hole exclusion, independent of all finite directed orientation censuses.

**Rank 17 application.** For a putative E404/A100 with 29 holes, the two possible outdegree multisets are 4×5,11×6,2×7 or 1×4,1×5,14×6,1×7. Using the same integer histogram transfer proved in 3cf2a017ab6d7c1733ad1b11316311f771493dba, include the new unconditional eight-point inequality. For the first multiset the exact final comparison is 70E≤28254; for the second it is 28E≤11298. Both force E≤403. In particular the order-17 score-908 endpoint can now have only 30 or 31 holes. This step continues to use the finite ordinary and signed bounds listed in the prior rank-17 packet. The general J inequality itself has no census prerequisites.

Run `node verify.js` for the integer application. The program uses the ordinary, nonnegative-hole, F and G bounds from the predecessor packet and checks each inequality on every relevant degree histogram at each rank, without invoking a numerical solver.
