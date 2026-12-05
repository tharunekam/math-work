# MO 460505: external planes through three directions

Resume the finite balanced Lobachevsky geometry problem from e7527f9a7b4f39be776c1dd2652918777c7aaa06. W102 owns operations generation 3. The existing work rules out point transitivity at (133,3,13). It leaves the unrestricted existence statement open.

Fix a root c and three distinct lines through c that lie in no common plane. Choose one point different from c on each line. The three points are distinct. If they were collinear, the plane spanned by c and the first two would contain their line and all three directions, contrary to the premise. The three selected points therefore generate a plane. It misses c and intersects each direction in exactly the chosen point. Conversely every external plane meeting the three directions determines exactly one such choice. Thus the number of external planes meeting the three directions is the product of the three punctured line sizes. At three points per line this gives eight distinct planes, one for each endpoint assignment. This strengthens the earlier two-direction coverage test.

The Lean work separates the finite-balance plane intersection theorem, the endpoint-to-plane bijection and its cardinal consequence. Additional scopes test group actions and candidate constructions. In the (183,3,21) parameter set the 91 directions and 10 directions per root plane give a projective plane of order nine. Projection of any external plane would supply a 21-point maximal arc of degree three. This is the previously published nonexistence argument for orders (2,9), DOI 10.1016/0097-3165(95)90009-8. No part of that classification is claimed as a new result.

The catalog root still requires a witness or a nonexistence proof covering all parameters.

## Pinned kernel verification and current target

At research revision 29e027a4ba1f4e5eb9076308ed24ce4fb85db841 the Lean 4.33.1 hosted job compiled the upstream statement and six research modules. All 22 named research declarations passed the independent axiom audit. The full command lines, stdout, recorded exit codes, and source hashes are in the retained verification artifact.

- Workflow: https://github.com/tharunekam/math-work/actions/runs/47487817459
- Artifact ID 15918789455, SHA-256 d296cfe35fe7b3868665c8ab0f7d4f9d9e1125676cd94440486ed2f95aec721f.
- Registered upstream revision dd6ddf0a43d7f68e563e0c11941fe4f291a36b96.

The 27-point translation plane is unique up to linear change of coordinates among elementary-abelian translation models on F₃³ in which every noncollinear triple generates. Its three non-affine line families have projective supports forming the sides of a triangle. Each side omits one of its vertices, cyclically. The four remaining short directions form a quadrangle. There are 234 quadrangles and 16 labelled choices per quadrangle, all in one linear orbit. In the associated 2,187-point candidate, a necessary condition is a complete 112-cap meeting every hyperplane in PG(6,3), with 109 three-dimensional vector subspaces supplying the non-short directions.

The 27-point example is a single plane. The requested 3-dimensional existence theorem remains open in this branch.

## Latest constructive checkpoint

A translation-invariant Steiner triple system on 2,187 points now has 2835 distinct certified 27-point triangle hulls. They comprise 2106 cosets of 26 vector planes and 729 translates of a nonvector plane spanning the seven-dimensional ambient vector space. Filling unused directions by ordinary triples gives a complete pair design with some 9-point hulls. The explicit completion has nonuniform plane sizes. See constructions/bose-host-verification.json and constructions/BosePlane27-receipt.json.

A balanced completion in this translation class requires at least 162 free translation orbits and at least 663 grids with two pairs of short diagonals. See constructions/GRID-ORBIT-BOUND.md and constructions/GridOrbit.lean. The field representation obstructions for local 13-, 25-, and 27-point planes and the finite certificates are retained separately.

All 22 declaration audit results, full command lines, raw compiler output and input hashes from successful run 47487817459 are checked into receipts/run-47487817459/. The prior full source archive is at commit 66f899ae342f2df67b8a252770447826d7975101. The current research sources are available as individual files.

## Fixed-line obstruction and verified research status

The particular Bose fragment cannot extend to a geometry whose triangle hulls all have 27 points. A seed of three points, 0, 3 and 26, forces 28 distinct points. Only 12 prescribed line orbits are needed. The proof and the complete witness are in constructions/BOSE-CLOSURE.md and constructions/BoseForced.lean. The existing family of 27-point planes remains an explicit local construction. Research has moved to testing other partial designs before extending them. The unrestricted original is still open.

The pinned six-module audit was expanded successfully to 21 research modules and 221 named declarations. All exit codes were zero and every axiom set was checked. Full receipt, commands and compiler output are in receipts/run-47490470423/. Exact checked commit fafd1c3d91a2b4e701d058c31707a85158d3c4b5. Hosted run https://github.com/tharunekam/math-work/actions/runs/47490470423 .

## Census and surviving partial assemblies

An exact enumeration of the 396 one-factorizations of K10 and 3,960 choices of distinguished vertex leaves 22 Bose presentations passing the four-row and 135-point tests. They give nine pairwise nonisomorphic 27-point planes. All 2,808 noncollinear triples in each plane generate the whole plane. Across 8,800 ambient embedding trials, 325 partial assignments passed the mandatory-closure test. These are trial counts and do not classify all embeddings. See constructions/BOSE-CENSUS.md, constructions/rigid-bose-screen.json, and symmetry/c11/bose-survivors.json. A second, stronger test on forced vector planes rejected that five-host placement. Of the 325 bare embeddings, 221 survive the stronger test. Another exhaustive slice with fixed row order and all normalized phases contains 174 survivors among 7,290 cases. The immutable five-host rejection certificate prevents repeating the failed assignment. A global completion still has to define every pair join and give every generated plane the same size.

In the latest full hosted run 25 research modules and 229 declarations passed, including the universal 12-orbit certificate. Of the 229 declarations, 116 use no axioms; the others use only subsets of propext, Classical.choice and Quot.sound. Full receipt: receipts/run-47491086342/ (commit 7780fbf731d3b5213b2a319ba3341ce592a1c71b; https://github.com/tharunekam/math-work/actions/runs/47491086342).
