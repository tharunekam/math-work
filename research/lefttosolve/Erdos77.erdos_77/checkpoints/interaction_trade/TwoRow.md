# Signed interaction bounds for satisfiable Ramsey replacement interfaces

Let the retained vertices be \(R\), the selected old endpoints be \(E\), and the selected new endpoints be \(W\), with cardinalities \(s,m,n\). Tag the three sets disjointly. The two fixed colorings on \(R\cup E\) and \(R\cup W\) agree on \(R\), and each avoids monochromatic \(K_k\). Every pair in \(E\times W\) is free to receive a color.

## When a residual yields a full avoiding graph

The full raw rectangle system includes every mixed \(k\)-set capable of becoming monochromatic. For each prospective color \(c\), if all fixed edges of the set have color \(c\), its crossing pairs form the rectangle forbidden from being entirely \(c\). A paint satisfying these clauses gives a full \((k,k)\)-avoider on \(R\sqcup E\sqcup W\). A clique missing either interface side already belongs to a fixed avoiding block. A clique meeting both sides would violate its own clause. Conversely, a full avoiding graph satisfies all the clauses. For \(k=3\), each mixed triangle has at least one fixed edge, so its prospective color is determined whenever its fixed edges agree.

Removing duplicate clauses or any same-color clause containing a smaller clause preserves satisfiability. In a pure-variable peeling round, an interface pair present in surviving clauses of only color \(c\) can be painted the opposite color. Pairs absent from both colors can be painted arbitrarily. Any clause removed in that round contains such a pure pair and is thereby satisfied. Reverse the rounds to extend any satisfying core paint to the full raw system. These are the operations used by the archived rectangle generator. A projection that simply drops clauses, retains only short rectangles, or permits a forbidden clique through a designated near pair requires a separate extension proof before applying the vertex bound. In particular, the near-pair alternative in `Erdos77InterfaceCore.hall_after_peeling` cannot by itself certify a full avoiding paint.

## The general bound

For a fully satisfiable actual instance, Ramsey minimality gives

\[
 s+m+n\le R(k,k)-1,\qquad m+n\le R(k,k)-1-s.
\]

If either interface side is empty, there are no pair costs, the empty hitter suffices in a satisfiable system, and zero interactions suffice. Suppose both are nonempty. On any finite \(m\)-by-\(n\) matrix \(w\) of strictly positive real pair costs, choose a reference row \(i_0\), take \(0<\epsilon<\min_j w_{i_0j}\), and set

\[
 u_i=\epsilon,\qquad v_j=w_{i_0j}-\epsilon,\qquad
 f_a(i)=\mathbf 1_{i=a},\qquad g_a(j)=w_{aj}-w_{i_0j}\quad(a\ne i_0).
\]

Then \(w_{ij}=u_i+v_j+\sum_{a\ne i_0}f_a(i)g_a(j)\), directly in each row. All endpoint offsets and all total pair costs are strictly positive. Some interaction factors may be negative. Transposing when the column side is smaller gives at most \(\min(m,n)-1\) interactions. On a partial set of active interface pairs, first extend the target costs by any positive value on inactive pairs, then restrict the resulting formula. Combining with the Ramsey bound gives the integer upper bound

\[
 \max\left\{0,\left\lfloor\frac{R(k,k)-1-s}{2}\right\rfloor-1\right\}.
\]

## Triangle avoidance and isolation

For \(k=3\), six vertices force a monochromatic triangle. Among the five edges from one vertex, three have the same color. An edge of that color among their other endpoints gives a triangle through the first vertex. Otherwise the three other endpoints themselves form a triangle in the other color. Consequently \(s+m+n\le5\), so \(m\le2\) or \(n\le2\). Every positive pair-cost matrix on such an interface has an exact representation with at most one signed interaction. When \(s\ge2\), \(m+n\le3\), so endpoint-additive costs alone suffice to represent every positive matrix.

Fix either orientation. Write a satisfying paint as a set \(S\) of pairs hitting all designated rectangles and containing no opposite rectangle. Select a minimum-cardinality feasible hitter \(H\subseteq S\). It retains opposite-color avoidance and is inclusion-minimal among all feasible hitters. Give its pairs cost 1 and all other pairs cost \(|H|+1\). The cost of \(H\) is \(|H|\). Every other feasible hitter contains an outside pair, since no proper subset of \(H\) is feasible, and therefore costs at least \(|H|+1\). This also covers \(H=\varnothing\). The representation above realizes these positive costs exactly, making \(H\) the unique minimum. Reversing the designated color gives the corresponding claim for the other orientation with its own hitter and cost profile.

`TwoRow.lean` formalizes the order bound for any enumerated full avoiding coloring, the small-side conclusion, exact representation of positive matrices on such an interface, and existence of an inclusion-minimal feasible subset. Its Ramsey order argument uses the pigeonhole proof above. `HitterIsolation.lean` separately states the price gap for positive integer costs. The complete-clause-to-graph equivalence, reverse peeling, and the general signed-interaction bound for arbitrary \(k\) are the written deductions above. These finite results impose no relation between Ramsey numbers at different scales.
