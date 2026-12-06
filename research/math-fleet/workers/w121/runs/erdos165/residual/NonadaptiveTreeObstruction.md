# Nonadaptive rainbow-tree obstruction for signed Hall cores

Generation 18. A side-selective Hall core has a rainbow spanning tree for each fixed sign-side selection, by SideSelectiveCore.md. It need not admit a single system of edge representatives for all sign choices. This note proves an exact recursive criterion for that stronger certificate and gives a counterexample, even after maximal tight-block contraction. This is an auxiliary obstruction, not a Ramsey coefficient or root solution.

## Model

Let U be a finite set of n vertices and C a family of n-1 distinct labels. Each label c has two permitted sides L_c^0,L_c^1 (equal for an unsplit label). The robust condition is

    |union_{c in J} L_c^{t(c)}| >= |J|+1

for each nonempty J subset C and each side selection t. Every side therefore has at least two vertices. Projected mixed sides can overlap. A nonadaptive tree certificate chooses an unordered pair e_c^i subset L_c^i for each side, such that for **every** t the labelled multigraph of the n-1 selected pairs is a spanning tree. For an unsplit label allow the two chosen pairs to be different; this only weakens the certificate requirement.

## Exact recursive criterion

Suppose n>=2. Call (c,{x,y}) a common-pair move if x!=y and x,y are in both sides of c. Delete label c, identify x with y (one vertex removed), and project every remaining side. A move is safe if the projected family still satisfies robust strict Hall. The original family has a nonadaptive tree certificate if and only if there is a sequence of common-pair moves reaching a single vertex with no labels. In particular the sequence is of safe moves. This is an existence criterion, not a claim that every safe move can be extended.

Necessity: for any particular fixed edge representatives, every selection must cover U. For each vertex v there is some label c with v in both representative pairs: otherwise one can independently choose for each label an edge avoiding v, contradicting coverage. The union over labels of the intersections e_c^0 intersect e_c^1 thus covers U. If every such intersection has size at most one, at most n-1 vertices are covered, impossible. Hence there is a label with e_c^0=e_c^1={x,y}. Contract that edge and delete its label. No other representative can become a loop (selecting it would already give a parallel edge to c, inconsistent with a tree). Every remaining choice projects to a spanning tree, since contraction of an edge in a tree leaves a tree. The projected sides contain those pairs and hence satisfy strict Hall (every nonempty edge subfamily of a forest touches at least one more vertex than its number of edges). Induct.

Sufficiency: if the contraction has a nonadaptive certificate, lift each of its representative pairs independently to a pair in the corresponding original side, using the quotient definition and distinct quotient endpoints. Add {x,y} for both choices of c. Each selected original graph is connected, since its quotient is connected and the identified pair is connected by c. It has n-1 edges counting multiplicity and n vertices, hence is a tree. Induct from the one-vertex empty graph.

For clarity, an individual common-pair move is safe exactly when there is no nonempty remaining label subfamily J and selected side union T with |T|=|J|+1 containing both x and y. A contraction decreases the union size by one exactly in this situation; original strict Hall excludes every other potential failure. This equivalence also covers the possibility of singleton projected sides.

## Small counterexample in the maximal quotient

On U={0,1,2,3} use labels p,q,r with sides

    p: {0,1,2}, {1,2,3}
    q: {0,3},   {1,2}
    r: {0,1,3}, {0,1,3}   (unsplit).

Strict Hall holds: singleton sides have size >=2; every pair of labels includes a size-three side; for all three labels the union contains {1,2} from p and {0,1,3} from r, hence all four vertices. But there is no safe common-pair move:
- p has only the common pair {1,2}. The q-side {1,2} is a tight union that contracts to a singleton.
- q has no common pair.
- r has common pairs {0,3}, {0,1}, {1,3}. For {0,3}, the q-side {0,3} is tight. For {0,1}, select p's first side and q's second; their union {0,1,2} is tight. For {1,3}, select p's second and q's second; their union {1,2,3} is tight.

The criterion rules out every nonadaptive certificate. The one crossing unsplit label r has three projected vertices, as required by maximal tight-block expansion.

## Realization with disjoint original signs and triangle-free graph

Replace each of the four quotient vertices i by a two-vertex block (i,0),(i,1), and add one internal unsplit blocker whose trace is that block. For p, take first clones of {0,1,2} and second clones of {1,2,3}; the two original sides are disjoint. For q take first clones of {0,3} and second clones of {1,2}. For r take first clones of {0,1,3}. This gives eight outside vertices and seven labels. The four blocks are maximal tight unsplit blocks: a nonempty set meeting k blocks has internal slack at least k before counting r, and r can be counted only when k>=3. Thus any set meeting multiple blocks has slack >=2, whereas each full block is tight. The robust condition lifts by the exact tight-block quotient theorem from generation 17. Any original nonadaptive certificate would select each internal two-vertex block edge (there is no choice) and would contract to a quotient nonadaptive certificate, impossible.

Realize the seven labels as reference vertices, with an edge precisely to each vertex of their original traces. Add one eighth reference vertex adjacent to all eight outside vertices. The original graph is bipartite, hence triangle-free. Its reference part is maximum independent: the strict Hall condition on any selected side family gives a matching of the seven active labels into the outside vertices minus an arbitrary chosen root; the eighth reference vertex matches that root. A perfect matching bounds the independence number by eight, attained by the reference part. Split p,q and the eighth reference vertex into adjacent pairs, using the specified signs for p,q and constant sign for the eighth. The eight outside vertices have seven effective blockers (five unsplit and two mixed) and their proper subsets have at least their own size in effective blockers, by the side-selective criterion. This is a genuine minimal signed deficiency core. It has adaptive rainbow tree witnesses but no nonadaptive one.

## Scope

This disproves a tempting stronger certificate strategy: choose one within-side edge for each sign in advance and verify all choices through a single elimination hierarchy. It does not disprove adaptive tree selection, which remains exact. The example is not rank-extremal and gives no asymptotic Ramsey bound. The accompanying Lean candidate establishes the general coverage/common-pair necessary condition and the exact finite counterexample tests using kernel decision procedures; the full recursive graph theorem and graph realization are mathematical proofs, not asserted as kernel-formalized.
