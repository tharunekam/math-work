# Heavy pairs forbid an entire face

In the K=8 generic support-minimal stationary limit with threshold one, all vertex face marginals are strictly below 1/4. Call a vertex heavy if its weight exceeds one half. A selected face cannot contain even two heavy vertices: at its third vertex, the product contributed by that pair alone already exceeds 1/4. Hence an alternating square cannot have three heavy vertices, since any one of its four possible covering faces would contain at least two of them. This argument applies to the unperturbed limiting weights together with their fixed cover.

Take distinct heavy B vertices x,y and any heavy A vertex a. If a sends to x but receives from y, choose a marked owner b sending to y, using domination. Its unit outgoing capacity means it receives from x. Now a→x→b→y→a is an alternating square with three heavy vertices. Reversing the roles of x,y handles the other mixed orientation. Thus each heavy A vertex either receives from every heavy B vertex or sends to every one of them. In the latter case it must be unmarked if B has at least two heavy vertices. In particular every **marked** heavy A vertex receives all heavy B vertices whenever B has at least two.

Every side has at most one unmarked heavy vertex by HEAVY_ATOM_CODES.md. For completeness, if x,y were both unmarked heavy, their marked owners a,b are distinct and supply a square. Its selected B middle costs at least min(x,y)>1/2 against the pair Hessian. The marked distinguishing B weight of a,b is at most 2−x−y<1, contradicting 8 min(x,y)≤3(2−x−y). Therefore a side with two arbitrary heavy vertices has a marked heavy vertex. If A and B both had two, the arc between a marked heavy on either side would be required to point in both directions by the preceding paragraph. Consequently **at least one entire side has at most one atom above one half**. All arcs between the heavy sets point in the same direction. This holds with any number of marked vertices or any finite support.

## Total exclusive masses

More generally let x,y>0 with x+y>1 and xy>G_A=max_a g_a, and write m=min(x,y). For every A vertex a sending to x and receiving from y, and every A vertex b sending to y and receiving from x, the four vertices form an alternating square. The faces {a,x,y} and {b,x,y} exceed their A marginals. Either {a,b,x} or {a,b,y} must be selected. At a fixed b the distinct a give distinct faces, each contributing at least m p_a. Hence

    m mass(X) ≤ min_{b∈Y} g_b,    m mass(Y) ≤ min_{a∈X} g_a,

where X,Y include **all** A vertices with the respective exclusive incidences. Marked domination and x+y>1 ensure both sets are nonempty. In particular if x,y>1/2 the total mass of each whole exclusive A class is less than one half; the class can contain arbitrarily many individual vertices.

Let H have at least two heavy B members and choose a marked owner b_i for i∈H. It receives from every other heavy B vertex. For every A vertex a receiving i but sending to at least one other j∈H, choose one such j. The square on a,b_i,i,j selects a face {a,b_i,i} or {a,b_i,j}. At b_i these faces are all distinct as a varies. If m is the smallest H mass, the full mass of this A union is at most g_{b_i}/m<1/2. In particular, for disjoint marked-owner groups of a heavy family, the sum of all the other marked-owner masses is less than one half for each distinguished group.

HeavySquareDirections.lean records the scalar pair-product step and the graph-theoretic consequences of a forbidden square on three heavy vertices, using incidence, marked domination and marked-row exclusivity. Its exact pinned Lean/Mathlib check is pending.
