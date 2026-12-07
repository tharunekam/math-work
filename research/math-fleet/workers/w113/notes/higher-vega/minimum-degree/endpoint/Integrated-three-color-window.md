# Arbitrary three-colorable graphs at small integrated degree shortfall

For a finite triangle-free graph with probability capacities \(w\), put \(D_G=\sum_v w_v(1/3-d_G(v))_+\). Suppose a three-coloring of its vertices has monochromatic unordered edge mass \(\epsilon\). If
\[
                 D_G+2\epsilon\le10^{-132},
\]
then \(\beta(G)\le1/50\). In particular, a properly three-colorable triangle-free graph with integrated degree shortfall at most \(10^{-132}\) satisfies the sparse-half assertion. The three classes may have arbitrary masses, and individual vertices may have arbitrarily small degree. The quantitative conclusion is an exact sparse half; the five-cycle itself is three-colorable and realizes equality.

Delete the monochromatic edges to get \(F\), of integrated shortfall \(D\le D_G+2\epsilon\). We show that any proper tripartition can be put under a cyclic host by deleting at most \(5D^{1/3}\) more edges for \(0<D\le10^{-4}\). The [three-class potential construction](Rounded-vanishing-circular-approximation.md) applies with nominal internal degrees \(L_0=L_1=L_2=1/3\), because their required sum equals the *total* of the three class masses. It does not prescribe any individual class mass.

For clarity, let \(w_i\) now denote the three class masses and set \(c_{i+1}-c_i=1/3-w_{i+2}\) in cyclic index order. These offsets are consistent since \(\sum w_i=1\). A class-\(i\) vertex has potential \(P(x)=c_i+d_{i+1}(x)\) and slack \(s(x)=(1/3-d_F(x))_+\). For any forward-oriented actual edge \(x\in V_i,\ y\in V_{i+1}\), the third-class neighborhoods of \(x,y\) are disjoint. Their uncovered mass is at most \(P(x)-P(y)+s(x)\), which consequently is nonnegative. In particular a wrong-way edge has \(P(y)-P(x)\le s(x)\).

Partition the potential axis into intervals of width \(\eta>0\) with a random shift. A wrong-way edge crosses a bin boundary with probability at most \(s(x)/\eta\). Summing with its true endpoint weights gives expected crossed deletion at most \(D/\eta\). Outside-bin surviving edges now use only the permitted color-successor direction when the bins are ordered by decreasing potential.

Within one bin, a transversal triple with odd XOR has exactly one edge since triangles are absent. Relative to its unique oriented edge, its third element belongs to the uncovered neighborhood complement. Summing this mass over all within-bin edges and bins gives
\[
       \sum_{\rm bins} T_{\rm odd}
        \le \eta\sum_{\rm within}e(F)+\sum_x w_x s(x)d_{i+1}(x)
        \le \eta/3 + D.
\]
The cross-class unordered mass in a three-part probability distribution is at most \(1/3\). In a bin with some color mass below \(\theta\), discard its links to that color for at most \(\theta\) times the bin mass and put the other two colors on adjacent sites of a cyclic column, with the first color treated as isolated. In any other bin, the [three-anchor parity estimate](Rounded-vanishing-circular-approximation.md) charges at most \(7T_{\rm odd}/\theta\) to realize that bin as a six-site cyclic column. These estimates apply for every fixed shift. Choosing a shift with no more than the expected inter-bin loss gives a total additional edit bound
\[
          D/\eta+\theta + 7(\eta/3+D)/\theta .
\]
With \(\eta=D^{2/3},\theta=D^{1/3}\), this is \(13D^{1/3}/3+7D^{2/3}\le5D^{1/3}\) for \(D\le10^{-4}\). At \(D=0\), use arbitrary positive upper bounds on the slack total and let them tend to zero, or use the zero-slack form directly. Under the numerical hypothesis the genuine total deletion \(\xi\le\epsilon+5D^{1/3}\) is below \(10^{-42}\) and the resulting cyclic completion's mean shortfall is at most \(D_G+2\xi<10^{-42}\). The [quantitative cyclic theorem](Mean-deficit-cyclic-halves.md) applies. Its \(C_5\) partition conclusion also holds if \(\beta(G)\ge1/50\) and \(\delta(G)\ge31/100\).

## Both four-cycle six-landmark configurations

Take any six distinct marked vertices such that no original vertex is adjacent to more than two. Suppose their induced graph is either a four-cycle and an isolated edge, or a four-cycle and two isolated vertices. Both cases satisfy the sparse-half assertion whenever the original minimum degree is at least \(1/3-10^{-134}\). More generally it is enough that the total weight \(b\) of vertices outside the normal supported types and the integrated shortfall satisfy \(D_G+2b\le10^{-132}\).

Label the four-cycle with its bipartition \(\{a,b\},\{e,f\}\), and write \(c,d\) for the other marks. The eleven possible normal pair types for the two-isolates case are
\[
                 ab,ef,cd,\;ca,cb,da,db,ce,cf,de,df .
\]
When \(cd\) is itself the isolated edge, its pair type is absent. A single proper coloring of the potential disjoint-pair graph works in either case:
\[
 \{cd,da,db,de,df\},\qquad \{ab,ca,cb\},\qquad \{ef,ce,cf\}.
\]
In the first class every pair has label \(d\); each other class is the three edges of a triangle on labels, hence pairwise intersecting. Any two physical vertices with a common marked neighbor are nonadjacent. Thus all three color classes are independent on the normal support. Assign exceptional vertices arbitrary colors, costing at most their total mass in monochromatic edges. For a genuine obstruction at minimum degree \(1/3-a\), the weighted incidence identity gives mass at most \(6a\) of vertices seeing fewer than two marks. At \(a\le10^{-134}\), \(D_G+2(6a)\le13a<10^{-132}\). This application neither rebalances the pair weights nor assumes that an original nonedge has large codegree.

The same argument applies to *any* six-label pair distribution whose mass on types outside a union of three pairwise-intersecting masks, together with its exceptional mass, is at most \(b\). No equality of weights between the three masks is required. [Exact verification](verify_integrated_three_color.mjs) · [Receipt](integrated-three-color-replay.json).
