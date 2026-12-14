# Erdős 552(ii): lower endpoint kq in characteristic two

## Scope

Existing W68/W103 forbidden-order support scope, generation 11, guarded claim 126542d640ff2a1b2180515977747a8fee994988. W9061569 owns the original problem and W103 owns the separate spanning-factor direction. Exact registered H2 at c2916d664b34002e22fd87e2d4ecc9f7f6acee67, research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. Continues the classical affine/projective polarity construction and support PRs #802–#805; no historical priority claim.

## Theorem

Let q be a power of two and k even with 4 <= k < q. Every integer order N in [kq,q²+q+1] admits a simple k-regular quadrilateral-free graph. This lowers the endpoint of #805 by q, in characteristic two only.

Proof. It is enough by #805 to handle kq <= N <= (k+1)q. Work over F_q. The reciprocal map on nonzero elements has exactly one fixed point (1), since a²=1 implies (a+1)²=0. Choose k/2 distinct reciprocal pairs, possible as k<=q-2, and let A be the union of their endpoints. Start with the k full fibers {(a,x):x in F_q}, a in A. Use all incidence edges between different fibers, x+y=ab, and all internal edges x+y=a². Each internal edge belongs to the perfect matching x -> x+a², with no fixed point since a != 0. Every vertex has exactly one neighbor in each of the k fibers, thus degree k. As in #805, two distinct vertices have at most one common neighbor: subtract their two equations to determine the base coordinate of a common neighbor, and then its second coordinate; equal base coordinates would force equal vertices.

Write N=kq+t with 0<=t<=q. Put s=t-(t mod 2). Select a subset T of F_q of size s invariant under x->x+1, a fixed-point-free involution. Introduce partial fiber {(0,x):x in T}, joining each to its k neighbors (a,x) with a in A. On each reciprocal pair a,b=a^{-1}, delete the old edges (a,x)--(b,x+1) for every x in T. These edges are present because ab=1 and x+(x+1)=1. They form a matching covering exactly the old vertices that gained a neighbor. All degrees are again k, and all internal matchings remain intact. The graph is an incidence subgraph and hence C4-free.

If t is odd, select any one full fiber, remove k/2 disjoint edges of its intact internal matching, and add one new vertex adjacent precisely to their k endpoints. The deleted edges and added edges restore every old degree and give the new vertex degree k. No old vertex has two neighbors in the selected fiber, so it shares at most one common neighbor with the new vertex. Two old vertices gaining the new common neighbor lie in the same fiber and could not previously share an old neighbor (their base coordinates agree and second coordinates differ). Thus C4-freeness is preserved. The final order is N in either parity. QED.

## Actual H2 consequence

For each fixed integer c>=1 and all sufficiently large powers of two q, set k=q-2c-2 (even, at least 4). The registered band is
    (k+c+1)² <= N < (k+c+3)².
Its lower endpoint exceeds kq by exactly (c+1)², and q>=k+c+3. Hence every order in the band is attainable. This gives a characteristic-two infinite sequence of degrees with no missing order, including offset c=1, where #805's original lower bound could not establish the full band for this sequence: (k+1)q minus (k+c+1)² equals q-(c+1)², positive for large q. For c=0, q=k+2 gives a large initial subinterval but does not cover the entire band. These constructions do not disprove H2 (which asks for arbitrarily large degrees with some missing order), do not establish H1 and do not solve the Ramsey root.

## Regression

verify.mjs (source commit 87ef42d799a7f68ad314bb526239594599454945) was executed in the JS runtime: four finite fields of sizes 8,16,32,64; 304 graphs, 194152 vertices, 3253308 edges, 141147516 unordered neighbor-pair checks, 46240 partial-fiber correction edges, 1132 internal-edge corrections, 144 odd orders and 16 lower endpoint instances. All assertions passed. Small fields exhaust the stated k,t ranges; larger fields sample as specified. The script checks field inverses, reciprocal pairs, exact edge deletion/insertion, symmetry, degree and common-neighbor uniqueness. This verifies finite examples, not the universal theorem; the latter follows from the proof. No new kernel verification or independent owner review is claimed.
