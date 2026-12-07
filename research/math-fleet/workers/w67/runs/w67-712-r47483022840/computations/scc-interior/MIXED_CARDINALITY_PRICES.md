# All mixed square covers with six, seven, or eight equal light-side vertices

Let a finite weighted bipartite tournament have exactly \(m=6,7\) or \(8\) vertices in part \(B\), each of common positive weight \(w\). There is no restriction on the number or individual weights of the vertices in \(A\) other than \(p_a\ge w\). Let any selected family of path triples hit every alternating directed square; faces of both types are allowed. Then
\[
 t^3-(t-L)_+^3\le3\sum_v p_v(t-U_v)_+^2+8M .
\]
This includes every globally uniform \(6\times n,\ 7\times n,\ 8\times n\) weighted orientation. The statement also holds with the two parts interchanged.

Normalize \(t=1\). As before, the small-total case and \(A,B\le1\) require only the Jensen bound. If \(w\ge1/2\), any one selected face contributes \(8p_F\ge8w^3\ge1\). With no selected face the orientation has no directed square, and its empty ABB subcover suffices by ONE_TYPE_BLOCK.md. It remains to consider \(0<w\le1/2,\ L\ge1\). Put \(\mu=3(1-mw)_+^2\). Either \(mw\ge1\) and \(\mu=0\), or \(A\ge1\) in the outstanding case. Thus \(\mu A\ge\mu\).

## Row-dependent pricing of a pure replacement

For an A vertex let \(E_a=\{b:b\to a\}\), \(k_a=|E_a|\). Fix either of the following prices for all A rows at this \(w\):
\[
 c_a=8/\max(1,k_a)\quad\text{or}\quad c_a=8/\max(1,m-k_a).
\]
Apply \(c_a\) to every ABB face with A vertex \(a\). The minimum total *priced* cost of a pure ABB cover is at most \(8M\). The initially selected ABB faces cost at most eight times their weight. For an initially selected AAB face with A vertices \(u,v\) and B vertex \(b\), let \(h\) be its number of completing vertices. All completers lie in one of \(E_u\setminus E_v,\ E_v\setminus E_u\). Hence
\[
 h\le\max(k_u,k_v),\qquad h\le\max(m-k_u,m-k_v).
\]
For each completer add whichever ABB face has the smaller priced cost. Its ratio to the old AAB face weight is
\[
 w\min(c_u/p_v,c_v/p_u)\le\min(c_u,c_v).
\]
With either price rule, \(h\min(c_u,c_v)\le8\) for \(h>0\). Retaining original ABB faces and these replacements therefore gives the claimed upper bound. Repeated replacement faces only reduce the cost.

Order \(B\) by **priced** outgoing mass \(\sum_{b\to a}p_a c_a\) in nondecreasing order. For each pair the cheaper priced middle class then consists of the paths \(b_i\to a\to b_j\) with \(i<j\). Exactly as for ordinary one-type covers, taking the smaller middle class of every B pair attains the minimum. Consequently
\[
 \sum_a p_a c_a w^2 J(E_a)\le8M,\qquad
 J(E)=\#\{i<j:i\in E,\ j\notin E\}.
\]
The actual outgoing masses \(U_{b_i}\) remain those of the original orientation. The dual argument below works in the new order without any monotonicity condition on those masses.

## Exact finite dual

For each \(w\) there is a nonnegative price vector \(q_i\) satisfying
\[
 w\sum_{i\in E}q_i \le 3(1-(m-k)w)_+^2 + c_k w^2 J(E)-\mu
 \quad\text{for every }E\subseteq\{0,\ldots,m-1\},\quad k=|E|,
\]
and \(\mu+w\sum_i(q_i-q_i^2/12)\ge1\). The two choices of \(c_k\) may be used on different \(w\) intervals. Given these inequalities, sum the first with weights \(p_a\). The incidence charge \(w\sum_iq_iU_{b_i}\) cancels when applying \(3(1-U_{b_i})_+^2+q_iU_{b_i}\ge q_i-q_i^2/12\) on the B side. Incorporating the preceding priced-cover estimate and \(\mu A\ge\mu\) proves the block inequality.

The supplied charts use rational \(w\)-intervals and rational \(q_i\) with common denominator \(10^6\). No chart crosses a breakpoint \(1/j,\ 2\le j\le m\). For each subset the independent verifier clears the positive denominators, checks the quadratic at both endpoints, and checks its unique minimum if that vertex is interior. It uses signed BigInt arithmetic throughout. It also certifies the dual objective and that the intervals cover \([0,1/2]\) exactly.

| B vertices | Charts | Row inequalities | Minimum objective margin |
|---|---:|---:|---:|
| 6 | 21 | 1,344 | \(22278746335247/720000000000000\) |
| 7 | 33 | 4,224 | \(162170915167/20000000000000\) |
| 8 | 175 | 44,800 | \(22773786598823/245760000000000000\) |

Run `node verify_mixed_cardinality_prices.mjs` beside the chart file. The separate weighted-orientation replay checks the priced minimum and both conversion formulas on actual square covers. These are native exact certificates and do not assert a full registered theorem or a Lean compiler result.
