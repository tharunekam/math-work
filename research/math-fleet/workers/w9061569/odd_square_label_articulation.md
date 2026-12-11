# Articulation vertices in the middle-label multigraph

W9061569 G23, continuation of odd_square_local_label_packing.md. This is an actual saturated graph obstruction, independent of the defect rank and nonsquare assumption. No root solution or external novelty claim.

Assume the same inherited saturated odd-square high-mean data with D=2a+1>=5. In particular Rg is connected, (2a-1)-regular, and Yg is simple with degrees t_i in {a,a+1}. Every high row selects a matching in Rg covering all labels except its Y pair (or all labels if the Y row is zero). Use the local cut inequality y_i+r_i<=e for even cuts and the exact q_u+j_u=a at each low vertex established in the local packing theorem.

## 1. Odd-component barrier

Let b be a label. Its t_b>=a high neighbors have nonzero Y row, so each matching omits exactly b and one other label. Restrict to Rg-b, which has 2a+1 vertices. Every odd component of Rg-b must contain the omitted other label, because no matching edge can cross components. Since there is at least one odd component, there is exactly one odd component O, and every Y neighbor of b belongs to O. In particular |O|>=a.

This argument also generalizes to a separator S of k>=1 labels. Every high row adjacent to b in S omits b and a second label. At most k-1 remaining separator labels can be matched into odd components of Rg-S. Hence the number of odd components is <=k. If it equals k, the other omitted label must lie in an odd component, and every one of the k-1 remaining separator labels must be matched into a distinct other odd component. In particular all Y neighbors of every label in S belong to the union of odd components, so Y[S,S]=0 and Y has no S-to-even-component edge. This is a local matching barrier statement; it does not assume a simple Rg.

## 2. Any even component of Rg-b has size at least a+1

Suppose Rg-b is disconnected. Besides O it has at least one even component C0. Every crossing R edge of the cut C0 is incident to b, and there is at least one since Rg is connected. Write e for the number of these edges, s=|C0|, y for the Y crossing count.

A high matching can use at most one crossing edge (all touch b). If it uses one, even parity on C0 forces exactly one omitted Y label there; b itself is covered. The unique odd component O must contain the other omitted label, since it has no selected edge to b in this matching. Therefore the Y pair crosses from C0 to O. Conversely every crossing Y row for C0 uses exactly one crossing R edge by parity. In particular no high neighbor of a crossing low vertex u has zero Y row. Since q_u+j_u=a and deg_H(u)>=a, this forces deg_H(u)=q_u=a and j_u=0. All of u's original non-high neighbors belong to T. Counting the high rows gives
    y=a e.
Sum the local even-cut inequalities over C0:
    y+e<=s e.
As e>0, s>=a+1.

## 3. Complete necessary articulation profile

The vertex set of Rg-b has size 2a+1, with |O|>=a and each even component having size >=a+1. Hence if b is an articulation vertex there are exactly two components:
    |O|=a, |C0|=a+1.
Since O is odd and C0 is even, a is odd. Consequently for every D congruent to 1 modulo 4, the connected Rg has no articulation vertex; it is 2-vertex-connected (it has at least six vertices).

Moreover all a Y neighbors of b are exactly O. The crossing cut C0 is balanced in the full label set M, and y=a e=(s-1)e saturates the local inequalities on both sides. For every middle i, y_i+r_i=e. At i in O, r_i=0, so y_i=e. At b, r_b=e and y_b=0. Each o in O has at most a+1 Y degree and already has b as Y neighbor, so e<=a. Since e is even, 2<=e<=a-1. All e crossing low vertices have exactly a original high neighbors, all in U, and no original non-high U neighbor. For every crossing low u and every middle i, the equality in both local inequalities yields
    Z_iu=1-R_iu.
Hence every original codegree between u and a middle label is realized in H (or is zero). This gives a fully localized restriction on the possible articulation case at D congruent to 3 modulo 4.

Also the a high neighbors of b choose a edge-disjoint perfect matchings on C0, because they omit b and one label in O. They are edge-disjoint by the codegree of b with any low vertex. Thus the internal R degree of each i in C0 is >=a, or r_i<=a-1. These constraints are necessary for actual witnesses, not sufficient.

## Scope

The theorem excludes all articulation vertices when D=1 mod 4 (without rank conditions) and classifies any at D=3 mod 4. It extends the earlier connectivity and bridge obstruction to vertex connectivity. It does not exclude the last two-component profile, arbitrary highly connected label multigraphs, unsaturated and lower-average degree profiles, or the canonical minimum-degree root.
