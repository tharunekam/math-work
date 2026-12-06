# Cross-augmented signed splitting and a puncture-resilient trace cover

Generation 22, Erdős 165. Auxiliary mathematical result, not an asymptotic equivalent, a new Ramsey coefficient, or a claim of literature priority. This is an enlargement of the permitted graph surgery, not an occupancy estimate. It removes the empty-support issue in the previous cycle-space method for a coordinated subclass of signings.

## Maximal bipartite augmentation of a signed split

Let H be a finite triangle-free graph, a=alpha(H), X an independent vertex set, and O=V(H)-X. A signing c assigns a bit c(x,u) to each edge from X to O. Replace each x by x_0,x_1, with u adjacent to x_{c(x,u)} whenever ux is a base edge. Retain H[O]. For any x,y in X (including x=y), join x_0 to y_1 exactly when their neighborhoods in O are disjoint. There are no other edges between split copies. This includes all ordinary split-fiber edges because a single outside vertex attaches to only one copy of each x.

The augmented graph is triangle-free: a triangle entirely in the copies is impossible because they are bipartite; one with two copies and an exterior vertex would contradict disjointness; one with just one copy would project to a base triangle; and an exterior triangle was already impossible. The new graph contains the ordinary independently signed split on the same vertices, because X is independent and every ordinary fiber edge is present. It is the maximal augmentation that preserves the chosen bipartition, the copy-to-exterior adjacency and H[O]. Every independent set projects injectively since a fiber remains an edge.

For an independent U in O, let L_i(U) be the set of x in X for which x_i has no neighbor in U. Let B_U be the bipartite graph on L_0(U) and L_1(U) with edges precisely when the signed outside neighborhoods are disjoint in O. Write N_{B_U}(P) for the right-side neighbors of P subset L_0(U). The exact augmented independence rank is

    alpha(F_c) = max_{U independent in O}
        [ |U| + |L_1(U)| + max_{P subset L_0(U)} (|P|-|N_{B_U}(P)|) ].

Indeed any independent set with exterior part U uses a left subset P and at most the right vertices outside N_{B_U}(P). Conversely taking all these right vertices, together with P and U, is independent. By the bipartite matching/vertex-cover theorem the expression in square brackets also equals

    |U| + |L_0(U)| + |L_1(U)| - nu(B_U),

where nu is maximum matching cardinality. Thus a safe signing exists exactly when one can make, simultaneously for all U and P as above,

    |U| + |L_1(U)| + |P| <= a + |N_{B_U}(P)|.

The formula also holds after deleting an exterior set Y: restrict U to O-Y, keeping the originally constructed copy-to-copy edges. One may further add edges using disjointness on O-Y, which can only decrease the rank.

## Coordinated signs and nonempty traces

Specialize to a bit coloring c(u) of the exterior, used on every incident split edge. Then every opposite-label pair of copies has disjoint exterior neighborhoods, so the augmented copy graph is exactly K_{|X|,|X|}. Every independent set on the copies uses at most one label. For an independent U in O, let N_X(A) denote the set of x in X adjacent to some vertex in A. The exact rank simplifies to

    alpha(F_c) = max_{U independent in O, i in {0,1}}
         ( |U| + |X| - |N_X(U intersect c^{-1}(i))| ).

In particular take all candidate sets W=P union U, where P subset X, U independent in O and |P|+|U|=a+1. Define their exterior traces

    T(W) = {u in U : u has a neighbor in P}.

Every trace is nonempty: if no edge meets P and U, then W is an independent set in H of size a+1. The candidate W lifts to an independent (a+1)-set in the coordinated augmented graph iff its trace is monochromatic. Necessity follows from the uniform label on the copies; sufficiency assigns every selected copy the opposite label of the trace, and retains U. Therefore a safe coordinated signing exists exactly when the trace hypergraph has property B (a two-coloring without a monochromatic edge).

This is a genuinely stronger test than merely restricting the ordinary signed split to global colorings. The latter only requires each local trace N(x) intersect U to be monochromatic, with different colors permitted for different x. In the augmented graph all local traces must have the SAME color. In particular the zero-space star-forest witnesses from PunctureResilientCover.md now have nonempty traces, and multiple star centers can be separated by a coloring.

## Robust property B obstruction

Let M(a)=R(3,a+1)-1, n=|H|, and b=n+|X|-M(a)>0. Let F be the inclusion-minimal distinct traces of all candidates. Fix any coloring of O, and let F_c be its monochromatic members. For every Y subset O with |Y|<b, the augmented graph with Y deleted remains triangle-free and has more than M(a) vertices. Hence it has an independent (a+1)-set, whose projected candidate avoids Y and has a nonempty monochromatic trace disjoint from Y. Taking a minimal trace contained in that trace preserves both properties. Thus the transversal number of F_c is at least b, and in particular |F_c|>=b. This works even when the ordinary compressed cycle-space family consists only of zero: there is no empty trace in F.

After any fixed Y0 of size y<b, the monochromatic members disjoint from Y0 have transversal number at least b-y, by adding a purported smaller transversal to Y0. In particular for m=|O| and y<=m, averaging uniformly over colorings and exterior y-sets gives

    sum_{T in F} 2^(1-|T|) * choose(m-|T|,y)/choose(m,y) >= b-y.

For y=0, counting only nonconstant colorings strengthens this to

    sum_{T in F} (2^(m+1-|T|)-2) >= b*(2^m-2).

All terms are nonnegative since 1<=|T|<=m. When m>=2 and all traces have cardinality at least r>=2, the last inequality gives
    |F| >= ceil( b*(2^m-2)/(2^(m+1-r)-2) )
provided r<m; if r=m there can be no such cover. These are necessary finite conditions, not sufficient for rank extremality. A singleton trace {v} exists precisely if some maximum independent set I avoiding v has a nonempty neighborhood of v in I entirely in X: remove v from its witnessing W to get I; conversely I union {v} is such a candidate. This exposes the remaining obstruction, which is different from the previous empty cycle space.

## Strict finite example

On V={0,1,2,3,4} take the path 4-0-2-1-3, so a=3. Split X={0,3}; O={1,2,4}. The only distinct traces from 4-element candidates are {1,4} and {2,4}. In detail, both candidates use P={0,3}, with U={1,4} or U={2,4}; the first has one neighbor for each selected split vertex, so it is a zero-cycle witness and lifts under EVERY ordinary edge signing. No candidate with |P|=1 can occur because H[O] has edge 1-2 and rank two. The second candidate has two neighbors at 0 and none at 3. Color 4 with one bit, and 1 and 2 with the other. Both traces are bichromatic, and the coordinated augmented graph has rank at most three; it has rank three because the two copies 0_0,3_0 together with vertex 4 are independent when color(4)=1. The ordinary split's rank is at least four for every signing, including all edgewise signings. The augmented graph has seven vertices, fewer than M(3)=8, so the example is not rank-extremal and does not settle Erdős 165.

## Scope

The matching and trace counting arguments are mathematical proofs. The Lean research module formalizes the augmented relation, triangle-freeness, projection and coordinated lifting/rank equivalence; its strict pinned compilation must be checked separately. The underlying exact Ramsey envelope is a finite assumption for the oversized witness, not an assumption about the asymptotic coefficient. The remaining task is to find, in a rank-extremal deletion-critical sequence, an independent split X whose trace hypergraph has property B after a sufficiently small puncture, or a safe general edgewise augmentation via the Hall inequalities. No complete solution or filing is claimed.
