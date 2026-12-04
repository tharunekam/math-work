# A square-core formula for both rectangular surpluses

Fix \(k\ge2\), and let \(C\) be the optimum cost on a rate-one exponential \(k\)-by-\(k\) core. All auxiliary optima below use the same core entries. Put
\[
 \theta_j=C-C_{k-1}^{-\mathrm{col}\,j},\qquad
 \eta_i=C-C_{k-1}^{-\mathrm{row}\,i},\qquad
 W=C-C_{k-1},\qquad
 G_{ij}=(C-C_{k-2}^{-\mathrm{row}\,i,-\mathrm{col}\,j}
                  -\theta_j-\eta_i)_+.
\]
A superscript means that the specified row or column is forbidden. Empty matching cost is zero. Write \(S=\sum_j\theta_j,\ T=\sum_i\eta_i\), and let
\[
 \Psi_{a,b}(G)=
 \Pr(U_j+V_i\ge G_{ij}\ \forall i,j),
 \quad U_j\stackrel{\rm iid}{\sim}{\rm Exp}(a),\
 V_i\stackrel{\rm iid}{\sim}{\rm Exp}(b),
\]
with the two families independent. For positive integer row and column surpluses \(a,b\), one exact core controls every interior dimension pair:
\[
 \boxed{\frac{\mathbb E e^{zC_{k,k+a,k+b}}}
  {\binom{k+a}{k}\binom{k+b}{k}}
  =\mathbb E\left[e^{zC-aS-bT-abW}\Psi_{a,b}(G)\right].} \tag{1}
\]
Here \(z\) is the unscaled physical mark, with the usual integrability condition. One can replace \(e^{zC}\) on both sides by the same bounded test of the selected edge-cost multiset. At \(a=0\) or \(b=0\) the interaction and cross-block factor are one and the corresponding one-surplus formula applies.

## Why one new row and one new column suffice

Compare a proposed cheaper enlarged matching of size \(k\) with the fixed core optimum. Decompose their symmetric difference into alternating cycles and paths after discarding common edges. Group each component of equal endpoint cardinality change zero separately, and pair each \(+1\) path with a \(-1\) path, as their counts agree. Every group preserves cardinality under switching, and at least one switched group reduces cost. New vertices can only be endpoints on an edge of the enlarged matching. A cycle or a \(-1\) path has no such endpoint; a zero-change path has exactly one; a \(+1\) path has two, a row and a column. The cheaper group therefore uses at most one new row and at most one new column. Conversely any such cheaper competitor certainly changes the optimum.

Let \(A_j\) be the minimum of the \(a\) new entries in old column \(j\), \(B_i\) the minimum of the \(b\) new entries in old row \(i\), and \(D\) the minimum of the \(ab\) entries in the entirely new rectangular block. Conditional on the core, these are independent exponentials of rates \(a,b,ab\), respectively. The candidates identified by the group argument have exactly four possible forms:
 
| New edges of a witness | Cheapest completion in the core | Required comparison |
| --- | --- | --- |
| One new-row entry at old \(j\) | \(C_{k-1}^{-\mathrm{col}\,j}\) | \(A_j\ge\theta_j\) |
| One new-column entry at old \(i\) | \(C_{k-1}^{-\mathrm{row}\,i}\) | \(B_i\ge\eta_i\) |
| One new-row to new-column entry | \(C_{k-1}\) | \(D\ge W\) |
| Separate new-to-old and old-to-new entries at \(j,i\) | \(C_{k-2}^{-\mathrm{row}\,i,-\mathrm{col}\,j}\) | \(A_j+B_i\ge C-C_{k-2}^{-\mathrm{row}\,i,-\mathrm{col}\,j}\) |

The two minima in the last row can always be attained together because the new row and new column are used by different edges and the core completion avoids their old endpoints. The first three threshold families are nonnegative by deleting appropriate optimal core edges. Their probability is \(e^{-aS-bT-abW}\). After imposing them, memorylessness leaves \(A_j=\theta_j+U_j,\ B_i=\eta_i+V_i\), giving precisely \(\Psi_{a,b}(G)\) for the last family. Finally, by row and column permutations the enlarged optimal row/column set pair is uniformly distributed over all pairs and independent of the optimal cost. Conditioning on the event that both are the core sets gives (1).

## A path switch removes the two-deletion optima

Relabel the core columns so that the optimal permutation is the identity, with edge costs \(d_i\). Let \(D_{ij}\) be the exact \((k-1)\)-matching optimum with row \(i\) and column \(j\) deleted. Define the savings \(w_{ij}=C-D_{ij}\), which can have either sign. Then
\[
 \eta_i=\max_j w_{ij},\qquad \theta_j=\max_i w_{ij},\qquad
 W=\max_{i,j}w_{ij},\qquad
 \boxed{G_{ij}=(W+w_{ij}-\theta_j-\eta_i)_+.} \tag{3}
\]
In particular \(0\le G_{ij}\le\min(W-\theta_j,W-\eta_i)\). Every row and every column containing a globally maximum-saving entry has identically zero deficit.

In the directed replacement graph let the length of \(u\to v\) be \(X_{uv}-d_u\). No directed cycle has negative length by optimality of the diagonal. A matching omitting output row \(i\) and input column \(j\) consists of a simple directed path \(j\to i\), the remaining unchanged diagonals, and possibly disjoint directed cycles. The path of length zero at \(i=j\) is allowed. Dropping cycles can only improve its cost. Consequently \(w_{ij}=d_i-\operatorname{dist}(j,i)\), where the terminal reward \(d_i\) accounts for the missing outgoing edge. With two missing rows and two missing columns, the same decomposition gives two vertex-disjoint simple directed paths, allowing length zero, and disjoint removable cycles. Every such pair makes a valid two-hole matching.

Take a pair constrained to omit row \(i\) and column \(j\). If the path starting at \(j\) and the path ending at \(i\) are distinct, their total savings are at most \(\theta_j+\eta_i\). If they coincide, their total savings are at most \(w_{ij}+W\). Conversely, suppose \(w_{ij}+W>\theta_j+\eta_i\). Choose a maximizing path from \(j\) to \(i\) and a globally maximum-saving path. If they intersect, switch their tails at an intersection. The resulting walks preserve the sum of the terminal rewards and lengths, and one starts at \(j\) while the other ends at \(i\). Each walk's savings are bounded by its corresponding maximum, because removing cycles cannot decrease savings. This contradicts the strict inequality. The two maximizing paths are therefore disjoint and realize total savings \(w_{ij}+W\) in a feasible two-hole matching. Taking positive parts proves (3), including the weak-inequality case.

This field also gives the next optimal augmentation cost. On the event that the core \(k\)-matching remains optimal, let \(W^+=C_{k+1,k+a,k+b}-C\). Then
\[
 W^+=\min\{D,\ \min_{i,j}(A_j+B_i-w_{ij})\}.
\]
Indeed comparing a size-\((k+1)\) optimum with the core optimum leaves one \(+1\) alternating path after grouping every other \(+1\) path with a \(-1\) path. All zero-cardinality groups have nonnegative switching cost by size-\(k\) optimality, so one augmenting path realizes the optimal increment. It either uses the entirely new block directly, or it enters the core at \(j\), leaves at \(i\), and gains the replacement saving \(w_{ij}\). Similarly size-\((k-1)\) and size-\(k\) optima with unique costs have nested row and column sets: any nonempty zero-cardinality group in their difference can be switched in both directions, forcing a tie in one of the two optima. Thus the preceding global increment on the same event equals \(W\). For every \(s\ge0\) we obtain the exact joint conditional survival law
\[
 \Pr(\text{core retained and }W^+\ge W+s\mid\text{core array})
 =e^{-aS-bT-ab(W+s)}
  \Psi_{a,b}\!\left(\big[(W+s+w_{ij}-\theta_j-\eta_i)_+\big]_{ij}\right).
 \tag{4}
\]
This supplies a threshold interaction for consecutive optimal cardinalities as well as for both rectangular surpluses.

## The remaining interaction as a positive integral

For \(a,b>0\),
\[
 \Psi_{a,b}(G)=\mathbb E_U
  \exp[-b\textstyle\sum_i\max_j(G_{ij}-U_j)_+]
 =a^k b^k\int_{\substack{u,v\ge0\\u_j+v_i\ge G_{ij}}}
   e^{-a\sum_j u_j-b\sum_i v_i}\,du\,dv . \tag{2}
\]
The first expression also has its transposed counterpart. The interaction can be nontrivial. For example, on a two-by-two core with \(X_{11}=1,\ X_{22}=10,\ X_{12}=X_{21}=20\), the optimum is eleven, \(\theta_1=\eta_1=1\), and \(G_{11}=9\). Strict positivity persists for an open set of exponential input arrays.

In (2) introduce independent positive Laplace parameters \(p,q\) for \(S+\sum_j u_j,T+\sum_i v_i\), and \(r\) for \(W\). Integrating their joint exponential against the positive core-and-interval measure, also with the factor \(e^{zC}\), defines a positive semidefinite sum kernel in \((p,q,r,z)\) wherever the defining \(L^2\) vectors are finite. Formula (1) uses the particular surface \(p=a,\ q=b,\ r=ab\), with prefactor \(a^k b^k\). This distinction matters: the sum of two parameter vectors on that surface need not lie on it. The identity exhibits the exact interaction among both surpluses and the cost, but no nonzero lower bound on its complex marked integral follows from Gram positivity alone.
