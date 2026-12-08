# Signed forest-quotient selection in the genuine relative boundary

This is a sufficient criterion for the complete-preceding-layer acyclic extension problem underlying MO-364725.R2.H2. It is not the complete registered statement. The proof is mathematical; no Lean acceptance is claimed.

## Theorem

Let X be a finite integrally acyclic n-dimensional simplicial complex on V containing every (n-1)-element face. Let M be its missing n-element faces. Write B for the transpose of the signed full relative boundary, with columns indexed by M and rows indexed by (n+1)-element cofaces. Each nonzero entry is a physical incidence sign.

Build a graph on M by using coface rows with exactly two nonzero entries as edges; retain a spanning forest. Write c for the number of its components. On each component choose signs epsilon_j in {+1,-1} by starting at a root and propagating along the tree so that each chosen tree row annihilates epsilon. For each physical row b form its projected vector q(b), with component coordinate sum of b_j epsilon_j over that component.

Call a projected row good if it has one or two nonzero coordinates, each a unit. If the good rows have rank c modulo two, X admits the required acyclic completion by actual physical faces. Other projected rows may have arbitrary entries. The criterion is independent of n, |M| and the rank of the original relative boundary.

## Proof

Actual acyclicity gives the integral surjectivity of the relative boundary B^T: each missing n-face r has boundary a cycle of X; choose a present integral chain with that boundary, subtract it from r, and fill the resulting cycle in the full simplex. Project to missing coordinates. This argument gives every coordinate unit and preserves surjectivity mod two. It is the exactness argument of the prior chordal-missing-faces milestone, not an assumption of arbitrary primitive-implies-unit.

The linear map from Z^M to Z^(M-c) plus Z^c sending a vector to its evaluations on the chosen physical forest rows and to its root coordinates is an integral isomorphism. Given these evaluations and root values, recover every child value from the parent using the unit coefficient on the child. The inverse is integral. In the resulting domain coordinates every remaining physical row has its root-coordinate part precisely q(b), since on the kernel of the tree rows each vertex value is epsilon_j times its component root value.

Make a second graph on the c components, using good projected rows of support two as edges; singleton good rows are available root labels. Every connected component must contain a singleton: if not, its binary indicator vector is annihilated by every good row, contradicting rank c. Choose a spanning tree in each second graph component and one singleton at any root. These c actual projected rows form a unit square matrix: starting at each singleton, solve successively along tree edges with unit coefficients. This holds for arbitrary signs. Select the corresponding physical cofaces along with the original forest cofaces. They are distinct, since projected original tree rows vanish. The resulting square physical matrix is unimodular, by the integral coordinate change followed by a block triangular matrix with identity on the first forest evaluations and the selected unit root matrix.

Add every missing n-face and the selected (n+1)-faces to X. Downclosure holds because all preceding faces are present and all n-faces are now present. No selected coface was already present, since it has a missing facet. The relative augmented chain complex of this extension over X is concentrated in two adjacent degrees, with precisely the transpose of the selected unimodular matrix as differential. It is integrally exact, hence the extension is acyclic by the long exact sequence, has unchanged dimension, and contains the required complete skeleton.

In particular, when every physical coface contains at most two missing n-faces, the criterion always holds: projected singleton rows are good, two-entry rows inside a forest component project to 0 or a signed 2 and hence vanish mod two. All other nonzero projected rows are good. Surjectivity mod two of the full relative boundary implies rank c for the projected rows, so the good ones suffice. No chordality is needed. The argument also permits higher multiplicities and signed cancellations when the good projected rows span. It does not establish the criterion on every registered input.

## Physical replay

The certificate starts with the cone over the complete two-skeleton on 23 vertices. It removes free triangle-tetrahedron pairs to obtain an integrally acyclic 24-vertex input with a complete preceding layer. The missing triangles include a tripartite family and an additional nontransversal triangle, so the Johnson graph has an induced four-cycle and some physical cofaces have three missing facets. Every vertex occurs in a missing triangle. The instance satisfies the numeric range n=3, m=24, |M|>=63. It need not be a nonpeelable instance; the point is a second sufficient condition beyond chordality, not a counterexample to private-ridge peeling.

The replay computes the full mod-two rank, both forest selections, signs, projected rank and exact determinant of the selected physical square matrix with sparse unit-pivot elimination. It checks the free-collapse certificate of the input and closure and inclusion of the output. Two calls to the exact JavaScript checker function agreed byte-for-byte. Ordinary reproduction: node check.js > replay.json && diff -u CHECK.json replay.json.

Historical witnesses preserved: sharp rank-twelve arbitrary restriction 84333f09e8ed2edbd323e69c974ea834efdc4138, strict run 47540822662; genuine exact rank-fifteen mathematical proof 0744ecae5b854363f8b45174c57aadcacc31abf2; initially marked lattice eff3fa89e0637cbcaf576640b0dc51ddb7d6cc5e, strict run 47538492985. The new theorem uses neither the false unrestricted primitive selection nor a rank-fifteen bound.
