# Six-position obstructions below one third

Every finite maximal triangle-free graph \(H\) with a failing six-position tuple and \(\delta(H)/n\ge 1/3-10^{-395}\) has a set of \(\lfloor n/2\rfloor\) vertices spanning at most \(n^2/50\) edges. The conclusion passes to any spanning subgraph. Here a tuple fails when each vertex is joined to at most two of its six entries, counted with multiplicity. No induced six-cycle or matching-profile premise is required. The proof gives a direct structural alternative in this branch with a much larger numerical degree window than the [unconditional VC bound](../Explicit-global-subthreshold.md).

Use normalized counting measure, \(\gamma=10^{-395}\), \(c=10^{-130}\). If two distinct nonadjacent vertices \(u,v\) have codegree below \(c\), maximality gives a common neighbour \(z\). The three independent sets \(N(u),N(z),N(v)\) cover all but mass \(\tau\le3\gamma+c\): the middle set is disjoint from the other two. The covered set is 3-colorable by assigning each point to any of its available sets. Renormalize it to mass one. Its minimum degree is at least \((1/3-\gamma-\tau)/(1-\tau)>1/3-2c\). The [single tripartite block construction](Rounded-vanishing-circular-approximation.md), with its three nominal floors all \(1/3\), deletes at most \(6(2c)^{1/3}\) to embed it in ordered six-cycle columns. No class-mass balance is needed. Return the discarded points as isolated inputs to a cyclic host. On the original weights \(\xi\le\tau+6(2c)^{1/3}<4\cdot10^{-43}\) and \(D(\mathrm{host})\le\gamma+2\xi<10^{-42}\). The [cyclic sparse-half theorem](Mean-deficit-cyclic-halves.md) applies. A fractional physical half rounds down to the integral floor half as follows. With unit vertex capacities first move mass between any two fractional coordinates: the objective restricted to their fixed sum is affine when they are nonadjacent and concave when they are adjacent. Choose a no-larger endpoint. Iterate until at most one fraction remains, then drop that fraction.

Suppose from now on that all distinct nonedges have codegree at least \(c\). The six entries must be distinct. A triple occurrence has a neighbour by the degree bound. If an entry \(a\) is repeated twice, each other entry must be adjacent to it, since any distinct nonadjacent entry has a common neighbour with \(a\). Then \(a\) itself sees four positions. Write \(F\) for the graph induced by the six labelled entries. It is triangle-free and has maximum degree two, since each landmark is one of the tested vertices.

## A support inequality on every subfamily

A normal vertex is adjacent to exactly two labelled landmarks and has type \(a\in\binom{[6]}2\). Write \(w_a\) for the type mass. The exceptional mass \(\eta\) is at most \(6\gamma\), since the six incidence counts sum to at least \(2-6\gamma\) and at most two per vertex. A type is inhabited precisely for the nonedges of \(F\): its size is the codegree of that pair. In particular each inhabited type has mass at least \(c\). Let \(S\) be the positive support. The incident mass \(s_i=\sum_{a\ni i}w_a\) is in \([1/3-7\gamma,1/3+5\gamma]\): the actual degree of the \(i\)-th landmark is in \([1/3-\gamma,1/3+5\gamma]\), and at most \(\eta\) of it is exceptional.

For disjoint types put \(h_{ab}=1-e(X_a,X_b)/(w_aw_b)\), using normalized ordered mass in the specified direction of the rectangle. Types sharing a label have no edges between them. For a point of type \(a=\{i,j\}\), the total candidate neighbour mass, including exceptions, is at most \(1-s_i-s_j+w_a\); its actual degree is at least \(1/3-\gamma\). Averaging its missing normal mass gives
\[
 R_a=\sum_{b\in S:\,b\cap a=\varnothing}(w_b/w_a)h_{ab}
 \le 1+15\gamma/w_a .
\]
For any three types \(a,b,d\) partitioning the six labels, independent sampling from their three actual classes gives \(h_{ab}+h_{ad}+h_{bd}\ge1\), by triangle-freeness. Any type dyad lies in at most one such triple. For any \(T\subseteq S\), sum its restricted row budgets and apply \(w_a/w_b+w_b/w_a\ge2\). If \(t(T)\) counts the perfect matchings of the six labels using only types of \(T\), this proves
\[
          2t(T)\le |T|+225\gamma/c,\qquad 2t(T)\le |T|.
\]
The last conclusion is integral. This argument does not require a positive interior point of an exactly balanced matching polytope.

The [complete integer verifier](verify_six_position_supports.mjs) visits all 32,768 supports in increasing mask order, propagates the inequality from all immediate subsets, tests \(F\), and takes the minimum mask under all 720 permutations. The [replay](six-position-supports.json) gives the complete result. Bits index \(01,02,03,04,05,12,13,14,15,23,24,25,34,35,45\) in that order. Subscripts on \(P_k,C_k\) count vertices.

| Mask of \(S\) | \(F\) | Occupied types | Matching triples | Labelled copies |
|---:|---|---:|---:|---:|
| 6654 | \(C_4+K_2\) | 10 | 4 | 45 |
| 6655 | \(C_4+2K_1\) | 11 | 5 | 45 |
| 7071 | \(C_5+K_1\) | 10 | 5 | 72 |
| 7100 | \(C_6\) | 9 | 4 | 60 |
| 7101 | \(P_6\) | 10 | 5 | 360 |

In the two four-cycle cases the three intersecting families \(\{01,02,03,04,05\}\), \(\{12,15,25\}\), \(\{13,14,34\}\) partition all normal types, omitting \(01\) in mask 6654. Each family is independent in the actual graph. Discard the mass \(\eta\le 6\gamma\) and use the same tripartite argument as above, now with \(\tau=\eta\). Mask 7100 is precisely a tight induced six-cycle and \(0\le1-3\delta(H)/n\le3\gamma<10^{-320}\). The [uniform tight six-cycle theorem](Explicit-tight-six-subthreshold.md) closes it.

## Strict exclusion of the path and pentagon

In masks 7071 and 7101 the only matching triple containing \(a=01\) is \(\{01,25,34\}\). Moreover both \(w_{25},w_{34}\) exceed \(w_{01}+c/2\). To see this, for \(p=(-1,-1,1,-1,1,1)\) one has \(p\cdot s/2=w_{25}-w_{01}-w_{03}\) in both masks. For \(q=(-1,-1,-1,1,1,1)\) one has \(q\cdot s/2=w_{34}-w_{01}-w_j\), where \(j=02\) in mask 7071 and \(j=12\) in mask 7101. Both coefficient sums vanish. The two residuals are bounded in absolute value by \(21\gamma\); the additional inhabited types each weigh at least \(c\). These identities are checked edge by edge by the verifier.

Put \(E=225\gamma/c\). There are ten rows and five matching triples, so \(10\le\sum_b R_b\le10+E\) and \(R_a\ge1-E\) by the other nine upper budgets. The surplus \(\sum R_b-10\) is a sum of nonnegative terms: twice the excess of each triple's sum of missing densities over one, the AM–GM surpluses \((r+1/r-2)h\) on matching dyads, and the full contributions \((r+1/r)h\) on the other dyads. For a matching dyad incident to \(a\), write \(r=w_b/w_a\). Its AM–GM surplus is \(rh(1-w_a/w_b)^2\ge (c^2/4)rh\), since \(w_b\le1\). For an unmatched dyad the full contribution is already at least the \(a\)-row part \(rh\). Consequently \(E\ge (c^2/4)R_a\ge c^2(1-E)/4\), impossible for the displayed parameters. The same reasoning excludes both shapes whenever \(\gamma\le c^3/4000\), \(0<c\le1\).

This exhausts all six-position obstructions. The numerical exponent 395 is a sufficient value; optimality is not asserted. The finite classification and incidence identities are exact arithmetic. The argument combining them with cyclic and tight-six structural theorems is an ordinary mathematical proof.
