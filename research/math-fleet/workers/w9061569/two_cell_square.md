# Two-cell endpoint injection and a near-square order obstruction

Continuation of core_defect_transfer.md, not a root proof. W103's rounded-cut and W18's centered-bound attributions are unchanged.

## Setup and unconditional pair bound

Let G be a finite simple C4-free graph. Its vertices partition into a core T of size t, ordinary vertices O each of degree k, and optionally one pole (epsilon in {0,1}) whose entire neighborhood lies in T. Write a_i=|N(i) intersect T| for i in T. Let P_i consist of the ordinary vertices whose unique core neighbor is i, and n_i=|P_i|. Holes and ordinary multiply covered vertices remain in O. No assumptions on their number are needed for the exact bound.

For distinct i,j in T, write a=a_i, b=a_j, U=(N(i) union N(j)) intersect T, and c=a+b-|U| (either zero or one by C4-freeness).

Every x in P_i has exactly k-1 ordinary neighbors. Distinct vertices of P_i have no common ordinary neighbor, since they already share i. The ordinary reach set R_i therefore has size n_i(k-1). Furthermore, no edge joins P_i to P_l if l is a core neighbor of i: such an edge, together with the two ownership edges and i-l, would give a C4. Each vertex has at most one neighbor in any given private cell, because two such neighbors already share their core owner.

Delete from O the private cells P_l for l in U, obtaining the middle domain Omega of size N-t-epsilon-sum_{l in U} n_l. Restrict R_i,R_j to Omega, forming X,Y. R_i loses at most n_i(b-c) vertices (it had none in the a forbidden cells); likewise R_j loses at most n_j(a-c). Every z in X intersect Y determines a unique ordered pair (x,y) in P_i times P_j. Distinct z cannot yield the same pair, since x,y would have two common neighbors. Hence |X intersect Y|<=n_i*n_j. Inclusion-exclusion now gives the unconditional inequality

 N >= t+epsilon+n_i(k-1-b+c)+n_j(k-1-a+c)-n_i*n_j+sum_{l in U} n_l.    (1)

This uses actual graph incidences, not a prescribed Gram matrix. It includes holes, ordinary multi rows, and a pole without any correction for their number; only the actual private cell sizes enter. It also permits varying core degrees.

## Shared core neighbor: the square cancellation

Define q_l=k-n_l and u=t+1-k. If c=1, put Q=sum_{l in U} q_l. Substitution into (1) gives the exact identity

 N >= k^2+u-1+epsilon-q_i*q_j+b*q_i+a*q_j-Q.              (2)

Thus if a,b<=u and all |q_l|<=B, then

 N >= k^2+u-1+epsilon-B^2-(4u-1)B.                      (3)

Indeed q_i*q_j<=B^2, the two cross terms are >=-2uB, and Q<=(2u-1)B. If all q_l>=0, omit the cross-term cost, improving 4u-1 to 2u-1.

In a fixed-offset extracted near-minimal-support profile, t,k,g are sqrt(N)+O(1), the number of ordinary multi rows is bounded, and n_l=g-a_l-b_l-m_l (pole indicator b_l, number m_l of ordinary multi neighbors). The previously established caps a_l<=u imply |q_l|=O(1). Therefore whenever N<k^2-O(1), with a sufficiently large explicit constant as in (3), the core has no two distinct vertices with a common core neighbor. Its maximum internal degree is at most one. This rules out all extensive core degrees >=2 below the majority-degree square, including unsaturated-multi configurations and the hole/pole cases. It does not rule out cores that are matchings.

## Low-degree window without pole or ordinary multi rows

Assume a_l<=u, no pole or ordinary multi rows, common core degree g=k-j and 1<=j<=u-1 (so u>=2). Holes are allowed. Now n_l=g-a_l and q_l=j+a_l. For a pair sharing a core neighbor the exact bound (2) simplifies to

 N >= k^2+u-1-j^2+a_i*a_j-sum_{l in U}(j+a_l).

Consequently N >= k^2-C with C=j^2+(2u-1)(j+u).

If no pair shares a core neighbor, the core is a matching plus isolates and D=sum a_l<=t. Its order ledger is N=t(g+1)+h-D>=t*g+h >= k^2-j(u-1) (since t=k+u-1 and u-1>=j). This implies the same bound N>=k^2-C.

In particular when g=k-1 and u>=2 bounded, such low-core profiles cannot occur at orders a positive linear distance below k^2. This is a family obstruction, not a universal forbidden Ramsey order. It does not cover u=1, unbounded leave support, arbitrary regular graphs, or majority degrees below sqrt(N).

## Strict separation from local core and cell checks

For t=4m>=12 let k=t-1, g=t-2, u=2. Prescribe T as a cycle on L=t/2 vertices (L>=6) and a matching on the other L. Thus a_i=2 or 1, D=3t/2. Use no holes, multi rows, or pole. Each cycle cell has n_S=t-4 even vertices, and each matching cell n_U=t-3 vertices. The order is

 N=t(t-1)-3t/2 = k^2-(k+3)/2.

These profiles are realizable by simple graphs satisfying all degree equations, every cell capacity and every core-involving C4 test (but NOT globally C4-free). For distinct nonadjacent core vertices join their cells by a matching saturating the smaller cell; in a larger matching-core cell omit a distinct vertex for each of the L smaller cycle cells. For equal size cells use perfect matchings. No cross edges join cells whose owners are adjacent. Within a cycle cell insert a perfect matching, and within a larger cell match exactly its L vertices omitted from the smaller-cell cross matchings (L is even). Every private vertex has exactly k-1 private neighbors and one owner. Every core vertex has degree g. Every ordinary vertex has at most one neighbor in each private cell, and all C4s involving a core vertex are excluded: for a core/ordinary pair there is at most one common neighbor, because the possible common core neighbor precludes the private cross edge; core/core pairs have at most one common core neighbor and no common ordinary neighbor. Same-cell private pairs share only their owner. The local degree-sum two-walk inequality holds: at a private vertex it is (g-1)+(k-1)^2=k^2-k-1; at a core vertex the value is a_i(g-1)+(g-a_i)(k-1), smaller. For t>=12 both are <=N-1. N is even, all handshake and cell matching parities are consistent, and the old core and multi caps hold.

Nevertheless for two cycle owners at distance two, a=b=2, c=1, |U|=3, all three forbidden cells have q_l=3, and q_i=q_j=3. Formula (2) requires N>=k^2-5. The prescribed N violates this by (k-7)/2>0. Regardless of matching choices, their private cells must have at least (k-7)/2 more two-step paths than endpoint pairs; some distinct private endpoints share multiple common ordinary neighbors. This is a strict separation from the listed local constraints, not a claim about W103 rounded cuts, arbitrary Gram realizability, or earlier spectral tests.

## Genuine controls and verification

Large genuine C4-free controls: take GF(q) characteristic two, q>=8, t=q-2 nonzero labels. The private graph y+w=xz has exactly one neighbor per cell, no loops and no C4; remove the cross matchings between adjacent labels on a t-cycle, insert the core cycle, and give each private vertex its owner. Degrees are k=t-1 and g=q+2. The core cycle is itself C4-free; cross matching deletion prevents new core/ordinary codegree collisions. This exercises the nonvacuous shared-core bound at arbitrarily large scale, though not the lower-degree window.

Local exact integer/bitset audit: 193 atlas graphs, 2 cubic graphs, 4 large cycle-core field controls, 4 field-hole controls, 8 field-pole controls; 17,930 markings, 129,776 pair bounds, 25,756 shared-core checks, 5,804 with holes, 10,837 with multi rows, 13,165 with a pole; 23,665 nonnegative-defect checks, 970 uniform-core identities, 10 low-core square checks. Five separating graphs at t=12,16,20,32,64 pass the stated local checks and fail the global endpoint budget. The source/results are in the run attachments; audit count is not a count of distinct graphs. This graph-level theorem is a mathematical proof; seven finite-set and arithmetic Lean auxiliaries were submitted to the pinned checker.

The strict checker has now succeeded: run 48850397434, job 150213966429, immutable source commit 0476f7fb43fd85b775162dedbe0611c0e84e90d7, source blob 8a3a97aa022013f60281182979097a1d56393ac3, SHA256 c8b84c19f69f59929da02ac3d0da12f4fd410dab9108cb60ccf0685438022346. All seven declarations accepted, zero exit, only Classical.choice, Quot.sound, propext. Pinned formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Lean 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Actual kernel outputs and all ten G16 historical receipts archived at 9502cebcae2ba1e8ac76a2ba049c80a846171d39. Current and immutable source bytes match for all five modules.

Two local Python audit executions were byte-identical. The archived source and JSON match independently computed local Git blobs 7f681e01851a16b81fc1586ac8213d2754bcc550 and ffb774cbc8ad2cc98ef81ea1300f982e285c6699, respectively. SHA256: source 8b3b9df45e8cd7f18c54437b4cad72404a33ea6c335204331206aa374482c168; results 77fde9437afaa61990a3f595b833e6feb493d2a37b6f0fe1a94235c0cce7c444. Replay with python two_cell_square_audit.py | cmp - two_cell_square_audit.json. The genuine large-degree cycle controls have high, not low, core degree; the lower-degree window was tested on ten actual small markings. The five separators are deliberately not globally C4-free. At t=64 the mandatory and actual excess of paths over endpoint pairs is 28. The graph-level extraction is still a mathematical proof, not a full Lean graph theorem.
