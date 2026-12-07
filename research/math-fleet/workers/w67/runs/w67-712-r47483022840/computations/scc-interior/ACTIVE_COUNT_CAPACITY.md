# How singleton signatures limit the mass opposite any number of active rows

Normalize the threshold to one and take the stationary limit of GENERIC_ACTIVE_REDUCTION.md. Suppose A has \(k\ge2\) strict-active vertices along the generic sequence and B has \(\ell\). Let \(B\) also denote the limiting total B mass. Uniformly over both support sizes,
\[
 B\le k-\max(1/4,(k-1)/6).
\tag{1}
\]
For \(\ell<k\) there is also a bound depending on the stationary moment,
\[
 B\le k-1+\max(3/8,\sqrt{3Z_B/4})<k-1/2 .
\tag{2}
\]
If \(r=k-\ell\ge2\), writing \(g=k-B\), we further have
\[
 g\ge\min\{(r-1)/4,\ 8(r-1)/(16+3(r-1))\}.
\tag{3}
\]
In particular \(B\le k-1\) when \(r\ge5\). None of these estimates assume a fixed number of markable B vertices.

## Signatures and uncovered capacity

B has distinct nonempty predecessor signatures on the k marked A rows. Let \(s_i\) be the weight of the singleton signature i, or zero if absent. Let N be the total mass of the nonsingletons, and write \(V=\sum_i(1-s_i)=g+N\). The k marked A outgoing capacities sum to at most k, hence \(\sum_T(|T|-1)p_T\le g\), \(N\le g\), \(V\le2g\). For every i, \(s_i\ge1-g\), since all other vertices are covered by the other \(k-1\) rows.

Set \(K=3Z_B/4<1/4\). Whenever \(s_is_j>K\), the square made by the singleton vertices and the marked A rows i,j has no selected face with both B endpoints, by the middle's stationary marginal bound. It therefore has a selected face using A endpoints i,j and a B middle of weight at least \(\min(s_i,s_j)\). The pair variation of the A rows at smooth perturbative minima yields
\[
 8\min(s_i,s_j)\le3E_{ij},
\]
where \(E_{ij}\) is the limiting weight of the *marked* B vertices distinguishing rows i,j. In particular \(E_{ij}\le U_i+U_j\le2\), and \(E_{ij}\le s_i+s_j+N\). There can be at most one singleton of weight greater than \(3/4\).

If \(g<1/4\), any two singletons \(x\le y\) have \(x\ge1-g>3/4\), a contradiction. In fact the same argument also follows from \(5x\le3(y+N)\le3(1+g)\). This proves the first absolute term in (1).

## An entire signature cannot consist of large singletons

Let H consist of indices with \(s_i>\sqrt K\). A nonsingleton signature \(T\subseteq H\) is impossible. If it occurred, the nonzero B-side direction
\[
 h=\sum_{i\in T}e_{\{i\}}-e_T
\]
would preserve all marked A outgoing masses along the generic sequence. Its positive quadratic coefficient would require
\(\sum_{i<j\in T}M_{\{i\},\{j\}}>\sum_{i\in T}M_{\{i\},T}\ge0\).
A positive pair term on the left gives a selected face with two of these B singletons. But their product is greater than K at the stationary limit, which is impossible. Positivity is taken at each smooth perturbative minimum with a fixed selected family, so only existence of a selected face is passed to the limit.

Consequently every nonsingleton consumes outgoing capacity on at least one index outside H. Its total mass N is at most \(V_L=\sum_{i\notin H}(1-s_i)\). With \(V_H=V-V_L\) this gives \(V_H\le g\). Write \(h=|H|\), \(q=\sqrt K<1/2\). At most one of the h weights exceeds \(3/4\), hence \(h\le4V_H+1\). Every outside index has deficiency at least \(1-q\), so
\[
 k\le1+4V_H+(V-V_H)/(1-q)
    \le1+\bigl(4+1/(1-q)\bigr)g\le1+6g .
\]
Here \(V\le2g,\ V_H\le g\), and \(4\ge1/(1-q)\). This proves (1) and its stronger moment-dependent version \(g\ge(k-1)(1-q)/(5-4q)\).

For \(H'=\{i:s_i>1/2\}\) with \(h'=|H'|\ge2\), the *combined weight of the corresponding A rows* is also bounded:
\[
 \sum_{i\in H'}p_{A_i}\le {2h'\over h'-1}K.
\]
For every \(i,j\in H'\) a selected face at A-pair i,j has middle weight above \(1/2\). At fixed i these faces are distinct over j and consume at least \(\frac12\sum_{j\ne i}p_{A_j}\) of \(g_{A_i}\le K\). Sum over i.

## Unequal numbers of strict-active vertices

Suppose \(B>k-1+\max(3/8,\sqrt K)\). Then \(g<1\), \(N<1\), and every singleton exceeds both \(3/8\) and \(\sqrt K\). For any pair the required distinguishing marked mass is above one. If at least two singleton vertices are unmarked, their pair can be distinguished only by nonsingletons, whose mass is below one. If exactly one singleton is unmarked and \(\ell<k\), all other marked B vertices are the remaining singletons. A pair involving the omitted index and another index is distinguished by at most one marked singleton of weight at most one. These contradictions give (2).

More generally at least r singleton indices are unmarked, including absent labels as zero. At most one of these r weights exceeds \(q'=\max(\sqrt K,3g/8)\): two such vertices would require distinguishing marked mass strictly above g whereas their pair is distinguished only by nonsingletons of total weight at most g. Therefore \(2g\ge(r-1)(1-q')\). If the maximum determining \(q'\) is \(\sqrt K\), this gives \(g\ge(r-1)/4\). Otherwise rearrangement gives \(g\ge8(r-1)/(16+3(r-1))\), proving (3).

For a three-plus-four split the k=4, \(\ell=3\) conclusion \(B<7/2\) implies \(A>6/5\) from \((A-1)(B-1)>1/2\). The same bounds give \(A>8/7\) for three plus five and \(A>10/9\) for three plus six. The standalone integer diagnostic tests the numerical implications on 72,000 signature/marking/budget configurations; it does not assume that a numerical configuration comes from a global minimum.
