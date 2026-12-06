# Common empty squares under coordinated isometries

For an \(n\)-cube \(n\ge2\), let \(N=n(n-1)2^{n-3}\) be the number of geometric squares, \(G\) the cube isometry group, and \(E(H)\) the set of empty geometric squares in a graph \(H\). For \(q\ge1\), the existence of a common empty square for **every** tuple \(g_1,\ldots,g_q\in G\) is equivalent to
\[
  \min_{g_1,\ldots,g_q}\big|\bigcap_{a=1}^qg_aE(H)\big|\ge1.
\]
Isometries may be chosen after inspecting the complete graph. The question here is exact simultaneous coverage of its host squares. A small positive frequency of uncovered squares can tend to zero.

**Unrestricted perturbations.** Given any square-free graphs \(H_n\) and any prescribed \(q_n=o(n)\), there are subgraphs obtained by deleting \(o(1)\) of all host edges such that every \(q_n\)-tuple has a common empty square. For \(q_n=o(n/\log n)\) there is also an ordinarily saturated square-free graph of density at least \(p(H_n)-o(1)\) with this property. In particular these statements apply starting with true edge maxima and preserve limiting maximum density. The resulting graphs need not be exact edge maxima.

## A simultaneous estimate

For events \(A_x\), \(x\in X\), determined by independent variables, join two events when they use a common variable. Suppose that this dependency graph has a proper \(r\)-coloring, and \(Z=\sum_x1_{A_x}\). Within each color class the indicators are jointly independent. By Hölder applied to the classes,
\[
 \mathbb E e^{-s Z/r}\le
 \prod_{\ell=1}^r\big(\mathbb E e^{-s Z_\ell}\big)^{1/r}
 \le \exp[-(1-e^{-s})\,\mathbb E Z/r].
\]
Taking \(s=\log2\) and using Markov gives
\(\Pr[Z<\mathbb EZ/2]\le\exp[-\mathbb EZ/(8r)]\).
There are at most \((2^n n!)^q\) ordered tuples. Thus it suffices that \(\mathbb EZ/(8r)-q\log(2^n n!)\to+\infty\).

Delete each host edge independently with probability \(t\), retaining the surviving edges of the input. For a fixed tuple, call \(F\) successful if all boundary edges of all \(g_a^{-1}F\) are deleted. At most \(4q\) independent deletions suffice, so \(\mathbb EZ\ge Nt^{4q}\). Each prescribed edge is used for at most \(q(n-1)\) faces \(F\), giving \(r\le 4q^2(n-1)+1\) by greedy coloring. Take \(t=\exp[-\sqrt{n/q}]\). For \(q=o(n)\), this goes to zero and \(Nt^{4q}=2^{n-o(n)}\). With probability tending to one every tuple consequently has at least \(Nt^{4q}/2\) common empty squares. With positive probability the deleted fraction is also at most \(2t\) by Markov.

A sharper finite cost applies when entire faces are inexpensive to mark. Mark each geometric square independently with probability \(a\); delete every edge on a marked square. The expected fraction of deleted host edges is at most \((n-1)a\). For fixed \(F\), success now requires at most \(q\) marks. Each marked-square variable is used for at most \(q\) test faces. The preceding estimate works with \(\mathbb EZ\ge Na^q\), \(r\le q^2\). In particular take
\[
 a=\left[32q^3 n\log(2n)/N\right]^{1/q}
\]
whenever this is at most one. Every tuple is blocked with probability tending to one and the deletion cost can be at most \(2(n-1)a\). This tends to zero for \(q=o(n/\log n)\). On the other hand, for any graph of vacancy \(v\), \(q\) independent uniform isometries have expected common-empty count \(Nv^q\). If \(Nv^q<1\), some tuple has no common empty square. Creating vacancy \(v\) from a covered seed requires deleting at least \(v/4\) of its host-edge count, by incidence double counting. The face-marking construction therefore attains the exponent of the elementary counting bound up to the indicated factors. This last comparison concerns sparse modifications without a saturation requirement.

## Permanent locks under further square-free additions

Independently label each host vertex outside, core or internal, with probabilities \(1-t,t/2,t/2\). At each internal vertex choose an ordered pair of distinct coordinate labels, called its mate direction and return direction, uniformly. Retain the input graph induced on the outside vertices. The graph on all remaining vertices consists only of the following complete paths. If two neighboring internal vertices select each other in their mate direction and choose the same return direction, and flipping that return bit at each reaches a core, retain the path from one core through the two internals to the other core. Every internal vertex belongs to at most one path. The cores at the two ends of a path are distinct neighbors. Thus, after suppressing those internal sites, we have a loopless multigraph on the cores; a cycle in the retained graph on these sites has length at least six. This new graph is square-free. There are no edges between the two parts. The expected fraction of original edges lost is bounded by \(2t\) when normalized by all host edges.

Fix the isometries and a target square \(F\). Mark all its inverse-image square vertices as cores, at most \(4q\) sites. For each distinct preimage boundary edge \(xy\), designate \(x+e_k,y+e_k\) as two fresh internal sites, requiring them to choose each other as mates and \(k\) as their common return direction. Such a \(k\) exists if \(n>24q+1\). Indeed at most \(12q\) sites have been used so far, each forbidding at most one flip from each endpoint; also exclude the direction of \(xy\). Greedily fix one choice in advance, independently of all random labels. Each base edge is now missing, since both endpoints are cores, and has a retained three-edge detour. It cannot be added in any square-free supergraph. The combined event uses at most \(12q\) sites and occurs with probability at least
\[
 \gamma=(t/(2n^2))^{12q}.
\]
Repeated or overlapping inverse-image faces cause no conflict since duplicate boundary edges are processed only once.

Any site involved in such an event lies within one bit flip of a preimage face vertex. Thus a site can be used by at most \(q(n+1)\binom n2\) different test faces. The same concentration bound applies with \(r\le12q^2(n+1)\binom n2+1\) and \(\mathbb EZ\ge N\gamma\). If \(q=o(n/\log n)\), take \(t=2^{-n/(48q)}\); then \(N\gamma\ge2^{3n/4-o(n)}\). With positive probability the original edge loss is at most \(4t\), and simultaneously every tuple has at least \(N\gamma/2\) permanently empty squares. Complete the new graph to any square-free edge-maximal supergraph. The locked faces survive and edge count can only increase. For a bounded \(q\) the original downward density cost can therefore be exponentially small.

These constructions obstruct exact coverage by the union of a prescribed small number of coordinate-isometric copies, even when the copies are selected globally and depend on the input. They allow the residual vacancy to tend to zero. The existence of covered or cofinally low-vacancy graphs at the unrestricted limiting edge maximum remains open.

## The optimal number of adjacent translations for saturated graphs

For any ordinarily saturated square-free \(H\), write \(C(F)=\{k:F+e_k\text{ contains a retained edge}\}\). Every geometric square \(F\) satisfies \(|C(F)|\ge2\). A nonempty square is fixed by translations in its two own axes. For an empty square, adding each missing side would create a four-cycle, so every side has a three-edge detour. Its external direction \(k\) belongs to \(C(F)\), because the far side of the detour is parallel to the given side in \(F+e_k\). If the four selected detours had the same external direction, their four parallel far sides would fill \(F+e_k\). This proves the claim. Therefore **any \(n-1\) of the \(n\) unit coordinate translations of \(H\) cover every square in their union**.

For every \(n\ge25\), even allowing the directions to be selected after inspecting \(H\), this number is necessary for some saturated \(H\) of density within \(24(n-3)\binom n2/2^n\) of the unrestricted edge maximum. The construction realizes every two-element set as \(C(F)\) in the same graph.

Fix two labels \(k,l\) and choose two more labels \(i,j\). Use a base \(ij\) square \(F\). From each of its four corners retain the \(k\)- and \(l\)-rungs, retain the two \(i\)-edges in \(F+e_k\) and the two \(j\)-edges in \(F+e_l\), and no other edges on this piece. The twelve retained edges form the three-edge subdivision of the four sides of \(F\), so there is no four-cycle. All four base sides are permanently missing in every square-free extension. Repeat the piece on each translate \(F+e_r\) for \(r\notin\{i,j,k,l\}\) and include the original piece. These \(n-3\) pieces live in distinct parallel four-cube fibers, and have no retained edges between them. This single gadget has \(12(n-3)\) sites. In every square-free supergraph, every \(F+e_r\) except for \(r=k,l\) stays empty, while those two translated faces contain prescribed edges. Thus \(C(F)=\{k,l\}\) permanently.

Now give each pair \(\{k,l\}\) its own translated copy of that gadget. They can be placed with disjoint vertex supports whenever \(2^n>144(n-3)^2\binom n2\), which holds for \(n\ge25\). Indeed each site of a previous copy and each site of a new copy forbid at most one translation. The inequality holds at \(25\) and the right-hand side grows at each subsequent step by a factor smaller than two. On their union of sites insert just the prescribed gadgets, and outside this union retain the induced subgraph of any initial square-free graph. This is square-free, and at most \(n\cdot12(n-3)\binom n2\) edges of the initial graph have been removed. Saturate while retaining these witnesses. If two unit translations \(k,l\) are both omitted, the corresponding \(F\) witnesses failure of the proposed cover. In dimensions \(4\le n<25\), a single gadget already disproves every *predeclared* choice omitting two translations. This sharp result concerns unit translations; the preceding entropy estimates concern arbitrary cube isometries.

## A lower bound at exactly half density with positive vacancy

For every fixed \(\alpha<2/3\) and all sufficiently large \(n\), there is a square-free graph with exactly half the edges in **every direction** and limiting vacancy \(1/16\) such that every tuple of at most \(\alpha n/\log_2 n\) isometries has a common empty square. No exact physical exchange of those copies can give even one occupied edge on that square. This is a lower bound on the number of copies needed for unrestricted covered outputs. An \(O(n^2)\) upper bound for every exactly half-density input is proved in [the adaptive physical exchange](adaptive_physical_majority_exchange.md). The sharp order between these estimates is open.

Let \(m<n\) be the largest multiple of four, and use \(h=n-m\le4\) selector axes. In half the selector layers put a graph odd on all squares with every main directional density \(p_0=1/2+1/(4\sqrt m)+O(2^{-m})\), using identical rounded integer counts. This exists by [exact directional profile realization](directional_profile_realization.md): its signed vector has norm tending to \(1/2\), strictly inside the \(1/\sqrt2\) ball, and the count parities agree. In the other layers use the [paired balanced quadratic seed](quadratic_subface_descent.md) with vacancy \(m/[8(m-1)]\). Give every selector direction full transverse parity. The graph is square-free, has vacancy \(m^2/[16n(n-1)]\), and every main direction has density \(1/2+1/(8\sqrt m)+O(2^{-m})\). Independently delete main edges with probability \(t=1/(8\sqrt m)\). All main rows still have density at least one half with probability tending to one, by the binomial tail estimate, since their excess after thinning is of order \(m^{-1/2}\).

Fix a tuple of \(q\le\alpha n/\log_2 n\) isometries. At least \(n-qh\) physical axes map back to main directions under every isometry. Test all squares on pairs of these axes. At most \(3q\) present preimage edges must be deleted for any given square to become empty in all the copies; every relevant edge was eligible for independent deletion. One source edge occurs among preimages of at most \(q(n-1)\) test squares. Greedy packing gives at least
\[
 \binom{n-qh}{2}2^{n-2}/(1+3q^2(n-1))
\]
independent tests. Each succeeds with probability at least \(t^{3q}\). Their expected number of successes is at least \(2^{(1-3\alpha/2-o(1))n}\), so the probability of no success is doubly exponentially small. Union over all tuple lengths and all tuples, at most \(\exp[O(n^2)]\) choices in total. Trim any remaining main-row excess to make the counts exactly half. This preserves every common empty square, leaves the selector rows balanced, and loses \(O(n^{-1/2})\) of the host edges from the original graph. The vacancy changes by at most four times this loss, so its limit remains \(1/16\). Taking \(\alpha\) to \(2/3\) slowly gives a sequence whose minimum copy count for covered output is at least \((2/3-o(1))n/\log_2 n\).
