# Sharp retained-direction cliques for monotone orders on one shore

Let \(n\ge2\). Identify one parity class of cube vertices with subsets \(R\subseteq[n]\) having a fixed cardinality parity. A translation of the origin is allowed. Fix a total order \(\prec\) on this shore. A set \(K\subseteq[n]\) is admissible at \(R\) if
\[
                R\mathbin{\triangle}\{i,j\}\prec R
                    \qquad (i,j\in K,\ i\ne j).
\]
Write \(\omega(R)\) for the maximum size of such a \(K\). If the order on the shore comes from a topological order of a square-free graph's parity orientation, the retained directions of an odd vertex are admissible there: otherwise that vertex and a later odd diagonal would both follow their two common even neighbors, giving a fully retained square.

Suppose that \(R\prec T\) whenever \(R\subsetneq T\) has the same parity as \(T\). This permits arbitrary orders within a layer and arbitrary interleavings of incomparable sets. Sort the subsets of each size \(r\) by their induced order. Call \(R\) a winner if it is the largest \(r\)-subset of at least one \((r+1)\)-subset. Then
\[
                    \omega(R)=r+\mathbf1_{\{R\text{ wins}\}}.
\]
Indeed \(R\) itself is admissible, since deleting any two elements moves down. Two directions outside \(R\) cannot belong to an admissible set, since adding both moves up. A gain of one must therefore retain every element of \(R\) and adjoin some \(j\notin R\). This works exactly when every swap \(R-i+j\), \(i\in R\), precedes \(R\), which is the winner condition on \(R\cup\{j\}\). The argument includes \(r=0,n\).

There are at most \(\binom{n-1}{r}\) winners in a layer. Use the oriented boundary matrix of the full simplex, with rows indexed by \(r\)-sets and columns by \((r+1)\)-sets. The leading nonzero row of a column is the winner associated with that column. Columns with distinct leading rows are linearly independent by taking the largest participating row in any proposed dependence. The boundary is contraction on \(\bigwedge^{r+1}\mathbb Q^n\) with the covector sending every standard basis vector to one. Split \(\mathbb Q^n=\mathbb Q e_1\oplus H\), where \(H\) is its kernel. Contraction maps \(e_1\wedge\bigwedge^rH\) isomorphically to \(\bigwedge^rH\) and kills \(\bigwedge^{r+1}H\). Its rank is exactly \(\binom{n-1}{r}\). This includes the augmented boundary at \(r=0\).

A uniform parity-class vertex contains each given coordinate with probability one half. Moreover the sum of \(\binom{n-1}{r}\) over either parity is \(2^{n-2}\). Consequently
\[
           \sum_R\omega(R)\le (n+1)2^{n-2}.
\]
In particular this cap holds for every total order refining a real height \(\sum_i w_i x_i\) with all \(w_i\ne0\), after translating the coordinates with negative weights. It is sharp: choose distinct positive magnitudes and order by that height. A gain of one occurs precisely when the coordinate of least magnitude is absent. Adding that coordinate makes every required swap decrease the height; if it is present, a swap deleting it for any absent coordinate increases the height. Exactly half the vertices gain one.

If a primary real linear height has a nonempty set \(Z\) of zero coefficients, fix the nonzero bits and consider the induced order on the parity coset of the zero axes. At a vertex, let \(r\) count the occupied nonzero coordinates after translating negative weights. The full clique size is exactly \(r+\omega_Z\), where \(\omega_Z\) is the clique size in the induced zero-axis order. Every occupied nonzero direction can be combined with the zero clique. An unoccupied nonzero direction cannot coexist with any zero direction, or another unoccupied nonzero direction, so a clique containing one has size at most \(r+1\le r+\omega_Z\). Thus sharp bounds on the induced zero-axis orders suffice. For a single zero axis its clique size is one.

Finally fix any ordering, even if it fails to extend inclusion. Let \(I_R\) count the pairs \(i,j\notin R\) with \(R\cup\{i,j\}\prec R\), and let \(W_R\) be the winner indicator in the \(r\)-layer. If an admissible set uses \(q>0\) directions outside \(R\), then \(\binom q2\le I_R\). If \(W_R=0\) it must omit at least one direction of \(R\). Hence
\[
 \omega(R)\le r+W_R+\min\left(I_R,\sqrt{2 I_R}\right).
\]
This follows from \(q-1\le\binom q2\) and \((q-1)^2\le q(q-1)\). The same layer rank bound applies to \(W_R\) for every order. If the mean of \(I_R\) is \(o(n^2)\) in some choice of origin, Jensen's inequality gives mean clique size at most \(n/2+o(n)\). This condition counts oriented two-coordinate additions; it does not impose an order on swaps.

## Comparisons between small blocks

Identify the parity shore with \(n-1\) independent chart bits by dropping coordinate \(0\). Flipping the pair \(\{0,i\}\) changes just bit \(i\); flipping \(\{i,j\}\) with \(i,j>0\) changes the two indicated chart bits. Partition the chart bits into blocks and put a total order on the possible words in each block. Suppose the shore order extends their product partial order, with arbitrary comparisons of incomparable tuples. At a given word call a chart coordinate downhill if changing that bit decreases the word in its block. For nonnegative label weights \(w_i\), the maximum admissible weight obeys
\[
 \omega_w(x)\le
 \sum_{\substack{i>0\\ i\ \mathrm{downhill}}}w_i
       +\max\left(w_0,\ \max_B\sum_{i\in B}w_i\right).
\]
In fact two uphill flips in distinct blocks increase the word in the product partial order. An admissible set therefore uses uphill bits in at most one block. If it contains label \(0\), pairing with that label disallows every uphill flip. Each chart bit is downhill at exactly half of all words, by pairing inputs that differ only at that coordinate. Consequently a largest block size \(K=o(n)\) gives mean unweighted clique size at most \((n-1)/2+K\).

The same bound holds for a lexicographic comparison of successive disjoint blocks whose internal orders depend on all preceding words. For flips in distinct blocks the earlier differing block decides the comparison and its context is unchanged. In particular two uphill flips in different blocks still cannot coexist in a clique. For every fixed preceding context, the pairing of words differing on a chosen bit again balances the downhill test. This conclusion applies to arbitrary orders inside the blocks.

The independent finite checks are in *monotone_shore_cliques.js* and *monotone_shore_cliques.json*. Run `node monotone_shore_cliques.js` and compare stdout with the receipt.
