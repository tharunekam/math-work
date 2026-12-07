# Three active outer diagonals are impossible for \(s\le1/3\)

In a finite maximal triangle-free graph with the tight six-cycle of landmarks and minimum degree \(n/3\), at most two outer matching diagonals \(A_i\)–\(B_i\) contain edges when \(h=1/3-\sum_i t_i\ge0\). Here \(|A_i|/n=|B_i|/n=t_i,\ |X_i|/n=x_i=t_i+h\). For the positive-\(h\) version, the argument even permits zero designated landmark mass in the limiting inequalities. The two assertions below have separate exact certificates.

## An interval attached to each actual edge

Suppose all three diagonals contain an edge. Use raw vertex-count units \(U_i=nt_i,\ H=nh,\ M_i=nm_i\), where \(m_i\) is the minimum cover mass of the diagonal. Every active edge \(ab\) has endpoint horizontal degrees summing to at least \(U_i+H\): their \(X_i\) neighborhoods are disjoint and both endpoints need at least \(U_i+H\) neighbors in their own triple. Each endpoint has at most \(U_i-1\) horizontal neighbors, since the designated opposite landmark sees all of \(X_i\) and is isolated from the matching diagonal. Therefore each nonisolated endpoint has horizontal degree at least \(H+1\). Every diagonal cover has size at least \(H+1\): it contains all nonisolated vertices on one side, or it contains all neighbors of an uncovered nonisolated vertex.

Because different active internal phases have an edge, the usual [opposite-pair inequality](https://github.com/tharunekam/math-work/commit/4e9d2cecaea0b3388c156aac5593746ec554372c) gives \(M_j+M_k\le n/3-2U_i\). To see these statements directly, if \(X_j,X_k\) are nonadjacent as entire sets, their vertices respectively miss all \(X_k,X_j\) as well as the covers \(M_j,M_k\), whereas the allowed missing masses are \(U_j+H,U_k+H\). Adding is already contradictory. At an actual edge \(X_j\)–\(X_k\), the two endpoints' nonneighborhoods cover \(X_i\), so \(|X_i|\le |X_j|-M_j+|X_k|-M_k\), which gives the claimed inequality. Since \(n/3=\sum U_i+H\), this implies
\[
                    U_i-U_j-U_k+H+2\le0.
\]

For phase \(i\) choose one matching edge and let \(P_i\) be the greater of its two endpoint horizontal degrees. Thus \(2P_i\ge U_i+H,\ P_i\le U_i-1\). Let \(S_i\) be the entire \(X_i\)-neighborhood of that endpoint. It has at least \(U_i+H-P_i>0\) vertices. Every member of \(S_i\) misses those same \(P_i\) opposite outer vertices, by triangle-freeness.

## Six boundary positions in the physical threshold order

In the original threshold order, let \(c_i\) count phase \(i\) vertices encountered so far and define \(Z_i=c_i+U_{i-1}\), with indices modulo three. Each \(Z_i\) is nondecreasing, starting at \(U_{i-1}\), ending at \(U_i+U_{i-1}+H\). A phase \(i\) vertex missing \(P_i\) outer neighbors requires
\[
                       Z_{i+1}\ge Z_{i-1}+P_i.
\]
Indeed its internal degree equals \(c_{i+1}+|X_{i-1}|-c_{i-1}\), while its outer degree is at most \(2U_i-P_i\). This order permits no cross-phase ties when all phases are active.

Mark the instant before the first member of \(S_i\) and after the last member of \(S_i\). The displayed guard holds at both instants; moving across a vertex of phase \(i\) changes only \(Z_i\). Between these marks \(Z_i\) increases by at least \(U_i+H-P_i\), since all members of \(S_i\) occur there. The six marks have just \(6!/2^3=90\) admissible orders. An upper-case letter is the beginning and its lower-case counterpart is the end. Tied instants across two different phases may be serialized, with no count increase between them.

For each order the checker propagates all affine lower bounds on each \(Z_i\). At an ending mark it also applies the lower bound from its own beginning plus the required mass. Comparison with the three final coordinate bounds gives legal linear inequalities. All 90 finite systems have explicit nonnegative integer combinations yielding
\[
         0U_0+0U_1+0U_2+0P_0+0P_1+0P_2+0H+d\le0,\qquad d\ge1.
\]
The largest \(d\) is 12. Hence all three matching diagonals cannot be active for any finite graph with \(h\ge0\).

## The positive-\(h\) limiting form

For \(h>0\), divide all masses by \(h\), so \(H=1\). Permit each matching cover a lower bound of one, and permit \(P_i\le U_i\), without any extra discrete landmark margin. Then \(S_i\) still has positive mass at least one. The opposite-pair inequality now gives \(U_i-U_j-U_k+1\le0\). The same 90 orders again all give an exact contradiction; the largest positive constant in this second certificate family is 24. This version applies to the non-strict weighted relaxation and establishes the exclusion without using a lower bound on a landmark atom.

Run the companion stdlib Python verifier in this directory. It enumerates all endpoint orders independently, reconstructs all admissible physical inequalities for both versions, checks every supplied coefficient and prints the exact receipt.
