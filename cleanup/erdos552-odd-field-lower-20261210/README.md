# Erdős 552(ii): lower odd-field endpoint k(q+1)

## Scope and attribution

Existing W68/W103 forbidden-order support, generation 12, guarded registry claim accd0e5b15840e1de441dadea681145e676083bd. W9061569 owns the root; W103 owns the spanning-factor direction. Exact H2 in c2916d664b34002e22fd87e2d4ecc9f7f6acee67 at research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. Continues the classical affine polarity construction and support PRs #802–#806. No historical priority claim.

## Theorem

For every odd prime power q and even k with 4 <= k < q, every integer order N in [k(q+1), q²+q+1] admits a simple k-regular quadrilateral-free graph. Together with #806 this gives the lower endpoint kq for even q, and k(q+1) for odd q. The odd-field lower endpoint improves #805 by q-k vertices.

Proof. By #805 it is enough to handle kq+k <= N < (k+1)q. Write N=kq+k+t with 0<=t<=q-k-1.

Choose a nonsquare delta in F_q*, and choose k/2 distinct two-element orbits of a -> delta/a on F_q*. This involution has no fixed points because delta is nonsquare, hence there are (q-1)/2 such orbits. Let A be the k chosen endpoints.

Start with the k full fibers (a,x) for a in A and x in F_q. Join distinct points whenever x+y=ab (including equal base coordinates). The cross edges give a perfect matching between every two distinct fibers. Within each fiber, the involution x -> a²-x has exactly one fixed point u_a=a²/2, whose loop is omitted. Thus every point has degree k except (a,u_a), which has degree k-1.

Choose a t-element set T invariant under x -> -delta-x. It exists for every 0<=t<=q because the reflection has one fixed point and (q-1)/2 pairs. Insert the t partial points (0,x), x in T, with edges to (a,-x) for all a in A. Every inserted point has degree k. Put W=-T, invariant under y -> delta-y. For each selected base pair a,b=delta/a delete the cross edges (a,y)--(b,delta-y) for every y in W. Those edges are present, distinct, and cover exactly the old vertices that gained a partial neighbor. This restores the original degrees, including the single deficit per full fiber.

For each base pair a,b, the remaining cross matching has q-t edges. Exclude the edge incident to (a,u_a) and the edge incident to (b,u_b) if they remain. This excludes at most two edges. Since q-t-2 >= k-1, choose k-1 distinct remaining edges (a,y)--(b,delta-y) avoiding both absolute points. Delete these k-1 edges. Introduce two new infinity vertices I_a,I_b. Join I_a to the k-1 deleted endpoints in fiber a and to its absolute point (a,u_a); do the analogous operation for I_b. The chosen endpoints are distinct and avoid the absolute points. Every affected nonabsolute old vertex loses one edge and gains one; each absolute point gains one; each new infinity vertex has exactly k neighbors. All base pairs are disjoint so there is no interaction. All old and new vertices now have degree k and the order is kq+t+k.

For completeness the common-neighbor bound is independent of the matching choices. For two distinct affine points (a,x),(b,y) a common affine neighbor (c,z) satisfies x+z=ac and y+z=bc. If a=b then x=y, a contradiction; otherwise (a-b)c=x-y determines c uniquely and then z uniquely. In particular two distinct points in the same fiber have no common affine neighbor. An infinity vertex I_a is adjacent only to points in its own full fiber, and there are no infinity-infinity edges. Two affine points can share an infinity neighbor only if their base coordinates coincide, when they have no common affine neighbor. An affine point and an infinity point have at most one common neighbor because each affine point has at most one neighbor in any given fiber. Distinct infinity vertices have disjoint neighbor sets. Thus every pair has at most one common neighbor, equivalently the graph is C4-free. All operations preserve simplicity. QED.

## Scope of H2 consequence

For the exact H2 band (k+c+1)^2 <= N < (k+c+3)^2 this improves the lower attainable endpoint but does not create a new fixed-offset asymptotic full-band family: the previous #805 and #806 already give infinitely many even degrees with all orders attained for each c>=1. In particular no bounded-gap conjecture is used and no nonexistence witness is claimed. The interval kq..kq+k-1 in odd characteristic is not covered by this theorem. The universal H2 and Ramsey root remain unresolved.

## Exact regression

The adjacent verify.mjs was executed before commit e96c9642afdaf2c78d8a932a5d62ddf7c2885e3e. Eleven odd fields (seven primes and four extension fields); 334 actual graphs, 78,301 vertices, 16,338,310 unordered neighbor-pair checks, 6,810 partial matching deletions, 19,355 hub matching deletions, 55 lower endpoints and 55 upper endpoints. All assertions passed. Small fields exhaust the indicated k,t range; larger fields sample as in source. It verifies inverses, reflection and reciprocal pair counts, distinct exact edge changes, symmetry, degree and common-neighbor uniqueness. This is regression, not a substitute for the universal proof above.

Written mathematics only; no kernel acceptance, independent review, or new submission. Owner integration requested.
