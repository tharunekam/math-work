# Tight odd-component separators and the number of articulation vertices

W9061569 G23; continuation of odd_square_local_label_packing.md and odd_square_label_articulation.md. W103's rounded-cut attribution is inherited. This is a necessary condition on actual saturated odd-square high-mean graphs, without defect rank or nonsquare restrictions. No root solution or external novelty claim.

Keep D=2a+1>=5, m=2a+2, and the actual label multigraph Rg and simple high-label graph Yg. Write Z=Y^T X. Its entries are binary and zero on R, and each column of X has at least a ones. For any label set S with k>=1 elements, the number of odd components of Rg-S is at most k, as established in the separator barrier. Call S tight when the number is exactly k.

## 1. General forbidden-edge capacity

For a tight S, any perfect matching in Rg must connect every label of S to a distinct odd component. This follows because each odd component needs an odd, hence positive, number of crossing matching edges, and there are only k separator labels. Thus a perfect matching uses neither an R edge internal to S nor an R edge from S to an even component.

Fix any such forbidden low edge u. Every high neighbor of u has a nonzero Y row (otherwise its selected R edges form a perfect matching). For any label b in S that is not one of the two endpoints of u, no high neighbor of u can have b in its Y pair. Indeed a high row adjacent to b omits b and one other label, and tightness forces the other label to lie in an odd component, with each remaining separator vertex matched into a distinct other odd component. Neither forbidden type can be selected. Therefore Z_bu=0 for every such b. Also Z_bu=0 at the two R endpoints of u.

If t_u is the number of original high neighbors of u and j is the number of its R endpoints lying in S (j=1 for an even-component crossing and j=2 for an internal separator edge), the distinct nonzero Y rows of these high neighbors supply 2t_u distinct middle labels: repetitions would give two common high neighbors of the same middle and low vertex. At most m-2-(k-j) labels are available. Hence the exact capacity is
    2t_u <= 2a-k+j.
Since t_u>=a, this forces k<=j.

## 2. Tight separator theorem

If k>=2, Rg-S cannot have any even component. Otherwise, since Rg is connected, an edge from S to that component gives j=1, contradicting k<=j.

If k>=3, S must be independent in Rg: an internal edge has j=2 and again violates the capacity. (It is already independent in Yg by the tight barrier.)

For k=2, if there is an internal R edge u, each of its at least a high neighbors has two Y labels, one in each of the two odd components. To see this, both separator vertices are used by u, so neither odd component can have any crossing matching edge, and each must have one omitted label. Each high neighbor uses a distinct label in each odd component by unique codegrees. Both odd components therefore have at least a labels. They contain exactly m-2=2a labels in total, so each has size a, forcing a odd.

In particular for D congruent to 1 modulo 4 every tight separator is independent in Rg and Yg (a singleton is trivially independent), and for every k>=2 it separates only odd components. For D congruent to 3 modulo 4 the only possible internal R edge of a tight separator occurs at k=2 with two odd components of equal size a. All results apply to actual saturated graphs and arbitrary completion defect rank.

## 3. Consequences for articulation

Suppose b is an articulation vertex, with O of size a odd and C0 of size a+1 even as previously proved. For any c in C0, remove b,c. The O component remains odd, and C0-c has odd total order, so there are at least two odd components. The separator bound makes {b,c} tight; the new theorem forbids even components. Thus C0-c is connected. In particular C0 itself is 2-vertex-connected (size at least four). Also for every o in O there is a high row with Y pair b,o, which selects a perfect matching of O-o. Therefore O is factor-critical.

There are at most two articulation vertices in Rg. If another d lies in O, the connected graph on b union C0 survives its deletion; every other component lies in O minus d and has size at most a-1, impossible by the earlier articulation sizes. If d lies in C0, the graph on b union O survives, and any other component must be the entire C0 minus d of size a. Thus every R edge from b into C0 is incident to d. Since there is at least one such edge, there is at most one possible d. Conversely if all edges from b into C0 go to d, deleting d indeed disconnects C0 minus d. The two articulation vertices, if present, are adjacent, with exactly e parallel edges between them, where e is even and 2<=e<=a-1. The two odd components after deleting both have size a and are factor-critical by applying the articulation argument at both vertices.

## Scope

These conditions strengthen the original component-connectivity theorem by excluding all even components of multi-label tight separators and almost all internal separator edges, and limiting the full label multigraph to at most two articulation vertices. They do not prove the last articulation profiles impossible, or exclude arbitrary highly connected Rg, unsaturated profiles, lower-average or regular witnesses. No claim of universal forbidden Ramsey orders.
