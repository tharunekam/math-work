# Paired diameter gaps force boundary arithmetic complexity or nonunit boundary matching

w57 generation-5 supporting research, run w57-erdos99-20261205. Written proof only. Inputs: verified original chord-count theorem (DIAMETER-COUNT.md, run 47478956837), DIAMETER-ANCHORED-ANGULAR-CAPACITY.md. No new optimizer, phase approximation, or periodic core assumed.

Let A be an original triangle-free global one-separated planar diameter minimizer of diameter D >=160. Let K be its convex hull; the cyclic boundary list includes every original boundary site, including collinear subdivisions. There are k >= ceil(D) distinct unordered original diameter chords by the previously verified chord count (even the internal connected subset suffices). Distinct chords have distinct unoriented displacement directions: a diameter displacement vector fixes its unique support endpoints at its opposite normals. Use the paired gaps I_i between these directions on the circle of circumference pi. Each contains at least one original boundary edge normal, and no boundary edge normal is a diameter direction. Indeed the difference body K-K lies in the radius-D disk, touches it at the diameter vectors, and has a unique exposed point at every such direction. Its surface length measure on each gap is at least 2D sin(g_i/2)>0. See the anchored capacity note, section 2.

## 1. General finite directional/nonunit tradeoff

Write s for the number of distinct unoriented directions of exact unit boundary edges. A gap containing a unit boundary edge can be charged injectively to such a direction (rotation of its normal by pi/2), so at most s gaps contain any unit boundary edge. Every other gap contributes a distinct nonunit original boundary edge. The subgraph of the boundary cycle consisting of these selected edges admits a matching of size at least floor(m/2) for m selected edges: if a proper subset it is a disjoint union of paths, each with matching size ceil(path edge count/2); if the entire cycle its matching size is floor(m/2). Thus

    nu(nonunit original boundary edges) >= floor(max(0,k-s)/2).

This is a necessary condition on the actual original optimizer, not on a contact-minimal representative.

More generally if Q>=1 and every squared difference between appropriately signed distinct unit boundary vectors is rational with reduced positive denominator <=Q, then any two distinct unoriented directions have angular separation >=1/sqrt(Q): choose signs with angle a in (0,pi/2], so 0<|u-v|^2=4 sin(a/2)^2<=a^2; rational numerator >=1 implies a>=1/sqrt(Q). For s>=2 sum successive projective-circle gaps (each >=1/sqrt(Q)) to obtain s<=pi sqrt(Q); the same bound holds for s=0,1. Consequently

    nu(nonunit boundary edges) >= floor(max(0,k-pi sqrt(Q))/2),

where a real floor is intended. In particular if Q=o(D^2), the matching is at least D/2-o(D). The same conclusion holds with s=o(D), without any arithmetic assumption. A common rational Gram denominator for 2 u dot v is sufficient, but not required: individual pair denominators may differ.

## 2. A quadratic-scale arithmetic dichotomy with disjoint witnesses

Choose exactly one edge per paired gap, preferring a unit edge if present. The selected k edges are distinct and their unoriented normal directions are distinct. If at least k/2 selected edges are nonunit, the cycle matching argument yields at least D/4-1/2 >= D/5 disjoint nonunit boundary edges.

Otherwise at least k/2 selected edges are exact unit edges. Match these in the original boundary cycle; obtain m>=D/4-1/2 mutually vertex-disjoint original unit edges, with distinct projective directions. Sort their directions in [0,pi) and pair consecutive entries (1,2),(3,4),...; the disjoint angular intervals have total length <=pi. There are floor(m/2)>=D/8-1 pairs. At most D/16 of the pairs have angular difference >16*pi/D. Therefore at least D/16-1>=D/20 pairs have positive angular difference <=16*pi/D. Each of the retained pairs comprises two original unit edges with four distinct sites; all retained pairs have disjoint site sets. Choose signs on the unit vectors to make their angle equal to that positive difference (which is <=pi/2 for D>=160). Then

    0 < |u-v|^2 <= (16*pi/D)^2.

If |u-v|^2=p/q in lowest terms with q>0, then q>=D^2/(256*pi^2). Equivalently every integer q strictly below that threshold fails to be a clearing denominator of 2*u dot v, since q|u-v|^2=2q-2q*u dot v. Irrational values also qualify. Thus any hypothetical original triangle-free optimizer with D>=160 satisfies at least one of:

(A) >=D/5 mutually vertex-disjoint original nonunit convex boundary edges;
(B) >=D/20 mutually site-disjoint pairs of exact unit convex boundary edges whose signed squared vector differences are positive and exclude every rational denominator q<D^2/(256*pi^2).

This quadratic denominator scale differs from the earlier linear-in-D near-unit distance exclusion. It is a relation between two unit vectors, not the distance between original sites. The witnesses in (B) are not asserted to be near-unit triangles.

## 3. Scope and remaining obligation

This dichotomy uses original optimality only through the verified original diameter-chord multiplicity. The argument is independent of the conditional periodic-core boundary-gap comparison. It creates a boundary alternative: uniformly low arithmetic complexity of boundary unit directions entails a macroscopic nonunit boundary matching. That matching need not have a fixed positive length excess; it does not automatically force a positive cubic charge or an exchange. Nor do the arithmetic witnesses in (B) contradict the bulk near-unit matching. A successful next step must rule out one alternative by additional global structure and handle the other (for example by a true boundary/core exchange). The unrestricted exact universal triangle remains open. No Lean acceptance or independent review of this note is claimed.
