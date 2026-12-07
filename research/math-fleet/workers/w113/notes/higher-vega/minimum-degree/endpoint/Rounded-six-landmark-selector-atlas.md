# Sparse halves under a rounded six-landmark degree bound

Let \(G\) be a finite maximal triangle-free graph, \(n=3k+r\) with \(r=1,2\), and \(\delta(G)\ge k\). Suppose six landmarks induce a six-cycle and every vertex sees at most two of them. Use the actual nine classes and counts of [the rounded defect calculation](Rounded-six-landmark-defects.md). Exactly one of the three outer diagonals contains an edge, and we label it \(A_0B_0\). Write \(T=t_0,\ u=t_1,\ v=t_2,\ t_i=(|A_i|+|B_i|)/(2n),\ s=T+u+v,\ R=1/2-s\), with \(u\ge v\). Assume \((6T,6u,6v)\) belongs to the original seven-tetrahedron middle polytope in [the one-active certificate](one-active-certificate/one-active-uniform-gap.json).

**Conclusion.** On 238 of the 264 terminal tetrahedra, \(n\ge32456r\) guarantees an ordinary set of \(\lfloor n/2\rfloor\) vertices inducing strictly fewer than \(n^2/50\) edges. The union of these tetrahedra has exact relative coordinate volume \(2454311/2466816\) (99.493%). The omitted 26 tetrahedra use a different structural chart. The volume is measured in the three parameter coordinates. Shared boundaries can be included when any incident certified tetrahedron applies.

| Physical selector | Tetrahedra | Sufficient \(n/r\) on this family |
|---|---:|---:|
| Nine-class mixtures | 78 | 32456 |
| Complementary outer selector | 100 | 23647 |
| Neighborhood of a matching endpoint or its exceptional common neighbor | 58 | 31027 |
| Two passive outer pairs | 2 | 10611 |

## Reweighting the actual graph

Set \(\epsilon=r/n,\ x_i^*=t_i+1/3-s\). Put weight \(t_i\) on each original \(A_i,B_i\), \(x_i^*\) on \(X_i\), and zero on the exceptional vertices. Distribute each class weight uniformly on its own original vertices. The polytope ensures the weights are nonnegative and sum to one. Both outer types at every index contain a landmark. Each \(X_i\) exists because maximality gives a common neighbor to the nonadjacent landmarks \(E_i,O_i\), necessarily of that exact two-landmark type.

The total variation distance from the original uniform weighting is at most \(d=7\epsilon/2\). Indeed the outer contribution to twice the distance is \(\sum_i|a_i-b_i|/n\le3r/n\). The three core discrepancies are \((\beta_i-r/3)/n\) and have total absolute value at most \(2r/n\). The removed exceptional mass is at most \(2r/n\). Every original vertex, including a vertex reweighted to zero, still has weighted degree at least \(1/3-b\) in its original neighborhood, where \(b=\epsilon/3+d=23\epsilon/6\).

A half in the modified weights transports to a true uniform fractional half at cost at most \(d/2\) in unordered edge energy. Clip each selected mass to its original vertex capacity, losing at most \(d\) mass, and refill in the original graph. Along this refill the already selected mass is at most \(1/2\), so the marginal edge cost is at most half the amount added. Dropping the excess above the floor-half and transfers between partially selected vertices round to an ordinary floor-half without increasing edge count.

## Four uniform physical inequalities

On a mixture leaf, the original proof only uses the nine allowed types, absence of the other two diagonal edges, and triangle-freeness in the core and matching triplets. These properties all survive rescaling. Its recorded upper bound therefore incurs only \(d/2\). On a passive leaf \(J=u+v\ge1/6\). Take \(X_0\), all \(A_1,A_2\), and \(1/6\) taken proportionally from \(B_1,B_2\). The two possible cross-pair costs sum to at most \(uv/(3J)\le J/12\); \(X_0\) has no edges to the selected outer classes. Again only \(d/2\) is lost on transport.

On a complement leaf \(J\le1/6,\ T\le1/6\), take all \(X_0,A_1,A_2,B_1,B_2\) and \(m=1/6-J\) from one active outer class. Its capacity \(T\) is at least \(m\) since \(s\ge1/4\). For an edge of the active outer diagonal the two horizontal degrees sum to at least \(x_0^*-2b\): each endpoint has degree at least \(1/3-b\), the two ordinary off-diagonal budgets have total \(2J\), and their disjoint \(X_0\) neighborhoods have total at most \(x_0^*\). Hence every nonisolated diagonal endpoint has at least \(h^*-2b\) horizontal neighbors, \(h^*=1/3-s\). If a nonisolated vertex sees at least half the \(X_0\) mass, its horizontal neighbors see at most half. Otherwise every nonisolated vertex sees at most half, and one side supplies at least \(h^*-2b\) such vertices by the same horizontal degree bound. Because \(m\le h^*\), at most \(2b\) of the extra selector must tolerate a vertical cost above \(x_0^*/2\). Each such unit costs at most \(x_0^*/2\) more than the original upper formula. Thus the true energy is at most
\[
            1/36-J/12-(u-v)^2/2+b\,x_0^*+d/2.
\]

For an endpoint leaf choose the higher horizontal endpoint \(a\) of any active edge. It has horizontal degree \(P\ge x_0^*/2-b\). When it has a neighbor \(z\in X_0\), that vertex has at most \(2T-P\) weighted outer neighbors. Its independent neighborhood in \(X_1\cup X_2\) has mass at least \(D_0-2b\), where \(D_0=1/3-2T+x_0^*/2=R+(u+v)/2-T\).

**The exception can itself supply the required independent neighborhood.** By symmetry take \(a\in A_0\). If \(a\) has no genuine \(X_0\)-neighbor, maximality with the opposing landmark \(E_0\) gives a common neighbor \(w\). This vertex sees the landmark \(E_0\). Sharing one of \(E_1,E_2\) with \(a\), or one of \(O_1,O_2\) with \(E_0\), is impossible. Its type is exactly the singleton \(\{E_0\}\), since it is outside \(X_0\). Every positive-weight neighbor of \(a\) then lies in the outer parity \(B\). Triangle-freeness bounds the \(B\)-mass adjacent to \(w\) by \(s-(1/3-b)\). The only permitted outer class of the other parity for \(w\) is \(A_0\), with mass \(T\). It cannot see \(X_0\). Therefore its independent neighborhood in \(X_1\cup X_2\) has mass at least
\[
 (1/3-b)-T-[s-(1/3-b)]=2/3-s-T-2b=D_0+x_0^*/2-2b .
\]
This uses the actual vertex \(w\) even though its assigned ideal weight is zero.

In either case select all \(A\), then up to \(R\) from that independent neighborhood, prioritizing \(X_2\), and fill from the unused part of \(X_1\cup X_2\). That part supplies a half because \(x_1^*+x_2^*-R=1/6-T\ge0\). Relative to the original endpoint formula, the cheap \(X_2\) allocation can lose at most \(2b\), and the amount that needs filling can grow by at most \(2b\). Their total penalty is at most \(2b(R+u-v)\), followed by \(d/2\) for the original graph. Neither the sign of \(1/3-s\) nor the locations of singleton defects impose another restriction.

## Reproduction

Run `python3 verify_rounded_selector_atlas.py` from this directory beside the unmodified one-active certificate folder at commit `b498f8c63cfc70c2d6e526ac00035d9f4b88a24f`. The standard-library checker replays the original 264 tetrahedra, 4,680 polarized bounds and actual source SHA256. It enumerates all 1,523 rounded defect states, recomputes each of the four stability bounds over the actual leaf corners, and sums the authenticated tetrahedron volumes. The exact thresholds and volume fractions are in [the independent replay](rounded-selector-atlas-replay.json).
