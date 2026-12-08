# Complementary lower rank and unrestricted duplicate count in dimension three

Restricted mathematical reduction of MO-364725, not a full registered step. This extends [duplicate pair contraction](../duplicate-pair/PROOF.md) and uses the actual exactness of the relative common-link/pair-link chain complex. It does not assert that any arbitrary primitive physical matrix has a unit minor.

## Complementary selector

Let X be an integrally acyclic n-dimensional complex and u,v a vertex pair for which C/E, the augmented common-link modulo pair-link chain complex, is integrally exact. Write its highest nontrivial chain groups as

    Z^S --A--> Z^T --B--> Z^U,

where S are the size-n common-link faces (duplicated top faces), T the size-(n-1) common-link faces outside the pair link, U the size-(n-2) common-link faces outside the pair link. Exactness says A is injective and im A = ker B. Empty coordinate sets are allowed.

If actual columns P⊆T of B form a basis of im B, put R=T\P. Projection ker B→Z^R is an integral isomorphism: given arbitrary x on R, write −B_R x uniquely in the basis B_P and insert its coordinates on P. Conversely, if a kernel vector vanishes on R then B_P applied to its P-coordinates is zero, hence it vanishes. Composing with the isomorphism A:Z^S→ker B shows A_R is square and unimodular. Thus the lifting construction of the preceding checkpoint works with no restriction on |S| when B has a physical basis. This proof uses the actual exact relation, not mere saturation of a standalone column lattice.

Consequences:

* If rank B≤15, the historical all-grade exact rank-fifteen theorem applies to the actual consecutive pair B,A. This gives a complementary rank test regardless of |S|.
* If n=4 and rank B≤16, use the historical exact triangle-to-edge rank-sixteen theorem on B,A. This is the correct grade for the lower member B, not an unconditional transpose assertion.
* If n=3, B is a relative edge-to-vertex incidence matrix. No bound on rank B or |S| is needed. Identify every omitted vertex coordinate with a single auxiliary root. A column with both endpoints retained is an oriented edge difference; a column with one retained endpoint is an oriented edge to the root; a column with no retained endpoints is zero. Take any spanning forest of this multigraph, including isolated vertices and the auxiliary root. The forest edge columns span every edge difference integrally by the signed tree path, also after deleting the root coordinate. They remain independent after deleting that coordinate: in the full incidence matrix any linear combination zero off the root has total coordinate sum zero, so is zero at the root too; forest independence follows by leaf elimination. Thus these actual relative edge columns form a basis of im B.
* If n=2, B maps relative vertices to the augmented empty coordinate (or zero); each nonzero column is +1. Again no rank restriction is needed.

In particular a minimum-ground dimension-three counterexample, assuming the conjecture on smaller grounds, has NO pair with an integrally exact relative common-link/pair-link chain complex, even when arbitrarily many original tetrahedra coincide after identifying the pair. This does not prove such a pair always exists, and the original and its registered steps remain open.

## Exact example beyond both rank-fifteen tests

Take vertices 0=u,1=v,2=w and 3,...,23 forming a path. C is the fan with twenty triangles w+i+(i+1), 3≤i≤22; E is the singleton vertex 3. Let X consist of the two cones u*C and v*C together with the triangle uv3 and all faces. Its quotient Q is the cone u*C. The relative lower map has 21 independent columns on the spokes from w, and projection of the upper map onto the twenty path edges is a diagonal signed unit matrix. The boundary product is zero. These complementary minors prove exactness in every relative degree (the augmented empty coordinate is absent). Hence X is integrally acyclic by the signed paired-kernel argument in the preceding checkpoint.

Complete Q by the cone at u over the entire two-dimensional skeleton on the other 22 vertices. Lift by taking both original copies of the twenty fan tetrahedra, one u-copy of every other quotient tetrahedron, and every uv+edge tetrahedron except the twenty base path edges. The lifted common/pair relative chain complex has precisely the twenty duplicated triangles and twenty omitted edges, with the same signed unit minor. It is exact. Thus the lifted complex is acyclic, contains X and has a complete two-skeleton.

[check.js](check.js) computes exact integer Bareiss determinants, verifies all BA entries, explicitly builds each physical complex, checks containment, complete skeleton, cone identities and the complete lifted relative index set. [CHECK.json](CHECK.json) records the two unit minors and face counts. The exact function was replayed twice in the JavaScript executor; both returned identical JSON. Reproduction in a normal checkout: node check.js > replay.json && diff -u CHECK.json replay.json. No new stock Lean verdict is claimed; this is a mathematical argument and a finite exact arithmetic replay only. The two historical low-rank inputs remain mathematical/computer-assisted, whereas the dimension-three forest argument is independent of them.
