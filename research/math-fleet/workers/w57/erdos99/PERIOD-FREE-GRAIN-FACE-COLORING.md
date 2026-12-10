# Six disjoint face classes in period-free original grains, without global injectivity

2026-12-10 UTC; w57 generation 3; run w57-erdos99-20261205.
Written mathematics, not independently reviewed or Lean-verified.
Inputs: ORIGINAL-DELAUNAY-STRAIN-BUDGET.md and INTEGER-BURGERS-CUTS.md (both written only). This is a new combinatorial lifting argument which does not require global positional injectivity of the corrected grain labels.

## 1. Exact six-class partition of a triangular lattice

Use axial coordinates (i,j) with unit basis e1=(1,0), e2=(0,1) at angle pi/3. Every elementary triangular face has a unique type and anchor:

  U(x) = {x,x+e1,x+e2},
  V(x) = {x+e1,x+e2,x+e1+e2}.

Set chi(i,j)=i+2j mod 3. For each type separately, the three anchor residues give three partitions of the ENTIRE lattice vertex set into elementary triangles. For U, the only possible anchors of a triangle containing y are y,y-e1,y-e2; their residues are all different. For V, they are y-e1,y-e2,y-e1-e2, also all different. Thus each of the six classes contains exactly one triangle through every lattice vertex. The six classes partition all elementary faces, not just all vertices.

## 2. Pull back without assuming injective labels

Let A be the original one-separated optimizer and T an original Delaunay triangulation, with b hull-boundary vertices. Suppose s faces are deleted, leaving edge-connected grains. Assume every retained face is a good short face, each with squared gaps <eta<=1/8, and each grain has a single-valued label map q to one unit triangular lattice, sending each face orientation-preservingly onto an elementary face. These are precisely the conclusions of the previous written Burgers correction. No agreement of labels between grains and no global injectivity within a grain are assumed.

Call a vertex deficient if it lies on the hull boundary or is incident to any deleted face. The set Z of such vertices has size z<=b+3s. Each other vertex has a complete original fan lying wholly in one grain (consecutive incident triangles share edges).

All retained angles are >pi/4. Indeed for squared sides a²,b²,c² in [1,1+eta], the cosine opposite c is at most (1+2eta)/2<=5/8<sqrt(2)/2 (denominator 2ab>=2). In particular at any vertex at most seven retained faces can occur, since their interiors have disjoint angle sectors with total angle <=2pi. At a nondeficient vertex v, the oriented label increments to consecutive fan neighbors make a positive turn of pi/3 for each face; the fan closes because q is single-valued. Its number of faces is therefore a positive multiple of six, and at most seven, hence exactly six. The six label faces at q(v) are each represented once in this original fan. This is local star bijectivity, not global label injectivity.

Discard all retained faces touching Z; let F be the surviving set. At most 7z retained faces were discarded by this last step. Give each F face the class of its image in the six-class lattice partition, using an arbitrary origin and oriented basis independently per grain. Two distinct faces of one class cannot share an original vertex: that vertex is nondeficient, so the two faces are in the same grain, and there is exactly one local original face representing the unique class triangle incident to its label. This also handles repeated labels at distant vertices. Thus F is partitioned into six families of pairwise vertex-disjoint ORIGINAL faces. Each family can be combined across different grains without conflicts.

Euler's formula gives

  |F| >= 2n-2-b-s-7z >= 2n-2-8b-22s.              (1)

For a more uniform statement define Z1 as Z union the vertices incident to any retained face touching Z. Then |Z1|<=z+21z=22z. Every v outside Z1 has one F face of each class in its full fan. So EVERY class contains at least (n-22z)/3 faces, because each such face covers at most three vertices. This latter bound is useful for choosing a low-strain class, even when the six class sizes are not equal.

## 3. Original near-perfect matching and strain selection

Use the prior written global strain budget: the sum of the three squared-side gaps of each retained face, summed over all these faces with incidences, is <=50 E, where E=O(D) is the original good-face area excess. For an arbitrary delta>0, the number of F faces with any gap >=delta is at most 50E/delta. Among the six classes there is a family of disjoint original faces all of whose side gaps are <delta of size

  t >= (2n-2-8b-22s-50E/delta)/6.                  (2)

For a triangle-free original optimizer one may select a nonunit original edge from each such face, giving t disjoint edges with squared lengths in (1,1+delta), excluding every positive rational squared-distance denominator q<=1/delta. The same bound applies if instead one only requires one positive gap <delta per triangle (choose the smallest positive one). The incidence sum is over original edges, not label edges.

Independently, under triangle-freeness choose the smallest positive gap in each F face without a threshold. The sum of these chosen gaps over all six classes is <=50E. There is one class of size at least (n-22z)/3 with total chosen gap <=50E/6. This gives a near-full original nonunit matching with average gap O(1/D) and an explicit total gap bound, rather than a statement about one selected minimizer.

By the Burgers-cut estimate, for eta=D^(-1/2) eventually, s=O(D^(3/2)), and b=O(D), n=Theta(D²). Therefore (2) gives

  t >= n/3 - O(D^(3/2)+D/delta).

In particular delta=D^(-1/2) gives t>=n/3-O(D^(3/2)), with every squared side gap below D^(-1/2). The exceptional fraction is O(D^(-1/2)). At delta=D^(-2/3) it recovers the previously written n/3-O(D^(5/3)) rate, now directly by a global six-class lifting without a mesoscopic physical grid or injective global label map. These estimates do not improve the fixed narrow 1+8/D native bound by themselves.

## 4. Scope

The exact six-class decomposition is independent of global optimality; optimality is used through the prior strain and cut budgets. It removes global label injectivity as an obstacle to near-perfect triangle and nonunit-edge packing. It does NOT remove global label injectivity as an obstacle to snapping all sites simultaneously, or make a rounded triangle an original exact one. Tiny dilation remains compatible with the necessary matching inequalities; the unrestricted Erdős 99 root is open. No native acceptance or upstream filing is asserted for this note.
