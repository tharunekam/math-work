# Exact Boolean search for the two residual five-hole profiles

This packet supplies a complete Boolean model for the fixed thirteen-point profiles 7208 and 7210. The model is designed for the pinned native Node environment and the isolated JavaScript runtime available during the workspace outage.

## Encoding

Every ordered vertex pair has an arc variable. Opposite arcs are forbidden. Each triple has three conjunction variables indicating a possible fork centre and one variable equal to their disjunction. The designated five holes are forced to be nonfork triples. Every remaining nonfork triple is ordinary.

Every four-set containing no designated hole must contain a fork. Exact vertex fork counts enforce the signed degrees through

    fork_degree(v) = choose(12, 2) − signed_degree(v) − 2 hole_degree(v).

The profiles have signed degrees 38 at vertices zero and one and 37 elsewhere. Balanced totalizers encode every exact count with both implications.

The outgoing-row cap is seven. Its analytic prerequisite is the sibling eight-row-bound/README.md. The source-set inequality is also encoded. The vertices with outgoing degree at most one form a set whose every four-subset contains a designated hole. The model enumerates those subsets directly and imposes the resulting minimum number of vertices of outgoing degree at least two.

Vertices in each listed symmetry group have identical signed degrees and identical membership in every designated hole. Their outgoing degrees can be sorted by relabelling. The input validator checks these conditions and disjointness of the groups.

## Verification and controls

Every returned SAT model is checked against every generated clause. A separate direct arc-matrix computation then checks all ordinary triples, holes, vertex degrees, outgoing rows and tetrahedra.

The saved controls include 32 deterministic random pinned positive cases and 32 corresponding wrong-degree negative cases. The cyclic 5,4,4 construction is a thirteen-point positive control with E=174, H=18 and F=156. All controls passed in the isolated JavaScript runtime. Four additional controls check exact ordinary-triple and pair-count constraints. A separate pigeonhole control verifies explicit deadline reporting.

An UNSAT result provides computational evidence. Proof extraction and the Lean combinatorial bridge remain pending. The original Erdős 712 statement remains open.

## Reproduction

Run the controls with

    node run.js controls

Run the remaining strengthened candidate with

    node run.js h5-7210-maximality-cuts 30000

The final argument is the discovery budget in milliseconds. Budget exhaustion returns a null satisfiability value. The original profile definitions and the pair-count profiles are also retained in profiles.json.

## Search engine provenance

The bundled engine is the unmodified asm.js MiniSat distribution from meteor/logic-solver, Git blob c97fc2d890a400f336bf295792b0b1ffb115ad75. The primary adapter source was reviewed against its upstream wrapper 95cdefbf720c087a728010b6b45427e19bbaa3ce. Both upstream MIT license notices are retained in vendor.

The engine performs the Boolean search. Direct witness validation is implemented in boolean-template.js.

## Monotone changes of outgoing rows

The sibling monotone-row-cuts packet proves three additional necessary conditions. At a maximum signed score, at most three vertices have outgoing degree at most one, and their set contains no designated hole. A low-degree vertex in a hole receives an arc from at least one of its two holemates. In the F=161, H=5 case, an absent arc u→v with k outgoing neighbours and t incident holes through that row obeys 11t≤5k whenever the reverse arc is also absent.

The profiles ending in -maximality-cuts impose these conditions. They also select a maximum-arc representative of the finite family with the prescribed ordinary triples and holes. At such a representative, a vertex of outgoing degree zero receives an arc from every other vertex. This normalization preserves existence of a candidate. The proof and exhaustive local-operation controls are in ../monotone-row-cuts/README.md.
