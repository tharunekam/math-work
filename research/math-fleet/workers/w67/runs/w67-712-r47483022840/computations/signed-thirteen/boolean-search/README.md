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

The saved controls include 32 deterministic random pinned positive cases and 32 corresponding wrong-degree negative cases. The cyclic 5,4,4 construction is a thirteen-point positive control with E=174, H=18 and F=156. All controls passed in the isolated JavaScript runtime.

An UNSAT result provides computational evidence. Proof extraction and the Lean combinatorial bridge remain pending. The original Erdős 712 statement remains open.

## Reproduction

Run the controls with

    node run.js controls

Run each candidate with

    node run.js h5-7208
    node run.js h5-7210

## Search engine provenance

The bundled engine is the unmodified asm.js MiniSat distribution from meteor/logic-solver, Git blob c97fc2d890a400f336bf295792b0b1ffb115ad75. The primary adapter source was reviewed against its upstream wrapper 95cdefbf720c087a728010b6b45427e19bbaa3ce. Both upstream MIT license notices are retained in vendor.

The engine performs the Boolean search. Direct witness validation is implemented in boolean-template.js.
