# Erdős 552(ii): all intermediate orders from partial affine fibers

## Scope and attribution

Continuation of the offered W68/W103 forbidden-orders support scope, generation 7 (claim 533e65f1106aaf6679667e2e2fafec04820b5df1). W9061569 retains ownership, and W103 retains the separate spanning-factor assignment. Exact H2: reduction c2916d664b34002e22fd87e2d4ecc9f7f6acee67, research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. The original affine polarity construction is classical; the preceding support PR #801 established the balanced-product lift. This is an explicit partial-fiber matching extension, not a claim of historical priority.

## Theorem

Let q be a prime power and k an even nonnegative integer with k<q. If q is odd, every integer N in [(k+1)q,q²] admits a simple k-regular C4-free graph. If q is even, the same holds for every even N in the interval. This strengthens the preceding balanced-product existence result. The k=0 case is trivial.

Proof. At N=q², or if q=k+1, use the preceding full lift. Otherwise write N=rq+t with k+1<=r<=q-1 and 0<=t<=q. (For even q, choose t even.) Work in F_q, reserving the base coordinate 0 for a partial fiber. Choose delta nonzero, nonsquare when q is odd. The involution a -> delta/a on F_q^* has no fixed point for odd q; for even q it has exactly one fixed point, because squaring is bijective. There are therefore at least k/2 disjoint two-element orbits (k<=q-3 for odd q in this case, k<=q-2 for even q). Let S be the union of k/2 such orbits, and take a set A of r nonzero field elements containing S.

Arrange A in a cyclic ordering with the k elements of S first, and each selected orbit consecutive. Join each base coordinate to the k/2 preceding and k/2 succeeding coordinates in this cyclic order. Since k is even and k<r, this is a simple k-regular base graph B containing the matching a--delta/a on S.

Add a new base coordinate 0 adjacent exactly to S. The affine polarity lift of this augmented base graph has vertices (a,b), with a in A union {0}, b in F_q, and joins distinct base coordinates a,c only if adjacent in the augmented base graph and b+d=ac. As in the preceding full lift, any two distinct vertices have at most one common neighbor: subtract their two common-neighbor equations and cancel the nonzero difference in their base coordinates (equal base coordinates force equal second coordinates). Thus arbitrary vertex and edge deletions preserve C4-freeness.

Choose a t-element subset T of F_q invariant under beta(b)=-delta-b. In odd characteristic beta has one fixed point and (q-1)/2 two-element orbits, so any t is possible; in characteristic two beta is fixed-point-free and every even t is possible. Retain all full fibers over A and just the vertices (0,b) for b in T.

Each new vertex (0,b) has exactly k neighbors (a,-b), a in S. Each old vertex gains either zero or one neighbor from the partial fiber. Precisely the old vertices W={(a,-b):a in S,b in T} gain one. On W the involution
    (a,-b) -> (delta/a,-beta(b))
has no fixed points since the first coordinate changes. Its pairs are old edges: the base matching is contained in B, and the second-coordinate sum is -b-beta(b)=delta=a(delta/a). Delete precisely this matching. Every vertex in W loses its one excess edge, no other old vertex loses an edge, and the new vertices lose none. The resulting graph is simple, k-regular, C4-free, with rq+t=N vertices. QED.

## Consequences for the actual registered H2

For each integer offset c>=2, every even k>=2 with q=k+2c+1 an odd prime power has **no missing order anywhere in the registered band**
    (k+c+1)^2 <= N < (k+c+3)^2.
Indeed (k+c+1)^2-(k+1)q=c²>=0, while k+c+3<=q. The theorem covers the full band. Taking arbitrarily large odd primes q gives infinitely many such k at every fixed c>=2. More generally any odd prime power q with k+c+3<=q and (k+1)q<=(k+c+1)^2 suffices. For offset c=1, q=k+3 gives the entire lower portion from the band's lower endpoint through (k+3)^2, but not its upper portion. The theorem does not establish the absence of missing orders for every sufficiently large k: bounded prime gaps near every integer are not available. H2 only asks for arbitrarily large degrees with *some* missing order. Thus this is an exclusion of a large class of search degrees, not a disproof of H2 or the Ramsey root.

The construction uses exactly kt/2 correction edges. It works for odd and even field orders, including nonprime fields. The odd-order coverage is genuinely non-product: t=1, for instance, is allowed. No reliance on a spanning-factor theorem or conjectural prime gaps.

## Verification

Run node verify.mjs, immutable source cd1f889b5475380e11f986f83f19737eb85d310a (blob 48e26bbb88ef8e9d23a67896ebaa3ef8d2f9487a). Executed exact code: 17 fields, 1,368 graphs, 354,699 vertices, 1,751,247 edges, 26,389,643 common-neighbor pair increments, 43,112 correction edges, 11,160 inserted vertices; all assertions passed. The script exhausts the tested small fields and samples the larger ones as specified in the source. It also tests 49,500 parameter pairs for band containment; 109,692,000 is the sum of the corresponding band lengths, NOT an enumeration of that many orders. Field inverses are checked for every nonzero element. The universal proof is the argument above, not finite extrapolation.

## Prior native FieldLift receipt, now terminal

The prior PR #801 source at ce352b867f1d7b75cc6ada9b3c705e5e1e774ed5 was checked successfully by run 48498362426, job 148986206120 on 2026-12-10 UTC. The actual terminal compiler log and pinned source blob were read; the four declaration reports and exact source digest are preserved in field-lift-native-receipt.json. The artifact metadata is also preserved there (the ZIP was not independently extracted). The new partial-fiber theorem is a written proof with exact computational regression; the new Lean support declarations, if checked, cover only the algebra and band arithmetic, not the entire finite graph construction. Owner integration and independent review remain required. No root review or upstream submission is claimed.
