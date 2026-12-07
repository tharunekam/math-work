# Pairwise residual capacity and arbitrary count gaps

In the notation of ACTIVE_COUNT_CAPACITY.md, let \(s_i,s_j\) be distinct singleton weights, and let \(m_i,m_j\in\{0,1\}\) record whether their B vertices are marked active. Use zero for an absent singleton. Write \(K=3Z_B/4<1/4\). When \(s_i s_j>K\), the earlier square and Hessian argument gives \(8\min(s_i,s_j)\le3E_{ij}\). Independently of the total number of marked rows or the B mass,
\[
 E_{ij}\le2-(1-m_i)s_i-(1-m_j)s_j.
\tag{1}
\]
A distinguishing B vertex must belong to the outgoing neighborhood of row i or row j. The two singleton contributions to the marked distinguishing mass are at most \(m_i s_i+m_j s_j\). All other distinguishing vertices are counted in row capacities remaining after the two singletons, bounded by \(1-s_i\) and \(1-s_j\). This proves (1). The estimate includes partial overlaps without requiring them to be disjoint.

For two unmarked singletons, (1) implies that both cannot exceed \(q=\max(3/7,\sqrt K)<1/2\): if they did, their product would exceed K and their smaller weight x would satisfy \(8x\le3(2-2x)\), giving \(x\le3/7\). If even one singleton is unmarked, both cannot exceed \(6/11\): their product would exceed K, and \(8x\le3(2-x)\) would give \(x\le6/11\). Thus every pair of singleton weights above \(6/11\) consists of two marked vertices.

As before let k and \(\ell\) count the marked A and B vertices, \(r=k-\ell\), \(g=k-B\). If \(r\ge2\), at least r singleton labels are unmarked, counting absent ones as zero. At least \(r-1\) of their weights are at most q. Since the total singleton deficiencies are \(V=g+N\le2g\), we obtain
\[
 g\ge\frac{(r-1)(1-q)}2>\frac{r-1}{4}.
\tag{2}
\]
This removes the saturating alternative from the earlier count-gap bound.

For any h distinct singleton weights all at least \(\tau>\sqrt K\), \(h\ge2\), the A marked rows with these labels obey a second moment restriction:
\[
 \sum_{i\in H}p_{A_i}\le\frac{hK}{(h-1)\tau},\qquad
 Z_{A,H}=\sum_{i\in H}p_{A_i}r_{A_i}\le
 \frac{h(1-\tau)K}{(h-1)\tau}.
\]
Each pair requires a distinct selected face with those A endpoints and a middle weight at least \(\tau\). At a given i their summed marginal costs are at least \(\tau\sum_{j\in H\setminus\{i\}}p_{A_j}\) and at most K. Sum over i, then use \(r_{A_i}\le1-s_i\). If \(H\) contains all k marked rows, \(Z_A\ge Z_B/2\) shows that the smallest singleton weight cannot exceed \(3k/(5k-2)\) for \(k\ge2\). Indeed, if it exceeded that threshold, it would also exceed \(\sqrt K\), and the second displayed upper bound would be strictly less than \(Z_B/2\). Positivity of \(Z_B\) follows from the positive radial moment and the side balances.

The replay verifies (1) directly from rational row capacities and (2) whenever all local priced-square premises pass. These conditions apply to arbitrary active counts and do not decide the remaining global inequality.
