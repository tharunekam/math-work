# Erdős 552(ii): lower endpoint via a single partial fiber

## Scope
Existing forbidden-order support, generation 13, registry claim 461d957f9118218d36fdafc25bf35a57ff01f2e0. W9061569 owns the root and W103 owns the spanning factor direction. Exact H2 is in c2916d664b34002e22fd87e2d4ecc9f7f6acee67, research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. This is an extension of the classical affine polarity construction and internal PRs #805–#807, not a historical priority claim.

## Theorem
Let q be a prime power and 4 <= k < q be even.
1. If q is even, a simple k-regular C4-free graph exists on kq-1 vertices. Together with the preceding construction (#806), the attainable interval begins at kq-1.
2. If q is odd, a simple k-regular C4-free graph exists on kq vertices provided either q = 1 mod 4 and 2(q-k+1) >= k-1, or q = 3 mod 4 and q-k+1 >= k-1. This is a sufficient condition, not a characterization. No intermediate orders between kq and k(q+1) are claimed by part 2.

## Proof
Use k-1 distinct full affine fibers over base coordinates A, and a partial fiber over b outside A with coordinate set T. Edges between distinct affine points (a,x),(c,y) satisfy x+y=ac. For each full base a add one new hub I_a adjacent only to selected points of that fiber. No hub-hub edges.

Any two distinct affine vertices share at most one affine neighbor: the base coordinate of a common neighbor solves (a-c)d=x-y, uniquely when a differs from c, and when a=c there is no solution since x differs from y. Two affine vertices can share a hub only when their base coordinates coincide, in which case they share no affine neighbor. An affine vertex and a hub can share at most one neighbor because every affine vertex has at most one neighbor in a specified fiber; different hubs have disjoint neighborhoods. Thus every graph of this form is simple and C4-free regardless of hub selections.

**Even characteristic.** Choose b nonzero and choose A of size k-1 from the other nonzero base coordinates (there are q-2, enough since k is even and k<q). The internal map x -> a²-x is fixed-point-free for every nonzero a, including b, in characteristic two. Choose T of size q-k as a union of (q-k)/2 internal pairs for b. Each partial point has one neighbor in each of the k-1 full fibers and one internal neighbor, hence degree k. Each full point has k-1 full-fiber neighbors (including its internal partner), and a partial neighbor iff ab-x belongs to T. Exactly k points in each full fiber have no partial neighbor; attach precisely these to its hub. Every old vertex now has degree k and each hub has degree k. The order is (k-1)q+(q-k)+(k-1)=kq-1.

**Odd characteristic.** Choose b=0 and put t=q-k+1 (even). We require T=-T, 0 not in T, |T|=t, with at least k-1 distinct nonzero a satisfying -a²/2 in T. The nonzero elements split into (q-1)/2 opposite pairs. For q=1 mod 4, -1 is square, so (q-1)/4 opposite pairs lie entirely in the nonzero coset -Squares/2. Each such pair contributes four distinct a; the other pairs contribute none. Taking t/2 pairs with priority for these achieves exactly min(2t,q-1) eligible a. For q=3 mod 4, -1 is nonsquare, so each opposite pair contains exactly one element of the coset and contributes two distinct a. Any t/2 pairs then give t eligible a. The stated inequalities and q-1>=k-1 guarantee the required set A in either case.

Each partial point has k-1 full neighbors plus its internal partner -x (different from x), hence degree k. Each full fiber has k-1 full-fiber neighbors at every point except its unique absolute point u_a=a²/2, where it has k-2. That absolute point has a partial neighbor by the choice of A. Precisely q-t=k-1 points in the full fiber lack a partial neighbor, none absolute. Attach its hub to these k-1 points and to its absolute point. Every full point and every hub has degree k. The order is (k-1)q+t+(k-1)=kq. This completes the proof.

## Exact regression
Executed the adjacent verifier before commit e22277f56d9502b3fd9c57ed269ead7db860ac96. It implements finite fields by polynomial arithmetic, tests nonzero inverses, verifies the odd-field capacity formula, constructs actual simple graphs and checks exact degree, edge symmetry, and uniqueness of every unordered neighbor pair. Seventeen field orders, 26 even-field graphs, 55 odd-field graphs, 28,432 vertices, 11,460,765 neighbor-pair checks, 15,240 hub edges and 94 odd-field capacity checks. All assertions passed. Larger fields use the explicit degree sample in source.

## Limitations
The new endpoints do not eliminate a new registered H2 band: they are below its lower boundary and the odd-characteristic condition does not apply to near-full degree k=q-O(1). The universal missing-order statement and Ramsey root remain unresolved. This is a small, reproducible construction refinement with no claim of native Lean verification or independent owner review. The proof requires no edge deletion, and may simplify future formalization of these two endpoints.
