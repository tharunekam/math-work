# The two-hole twelve-point endpoint

An admissible template consists of a tetrahedron-free ordinary 3-graph and a partial orientation of pairs. Opposite arcs are forbidden. An ordinary triple contains no vertex with arcs to both other vertices. A hole is a triple which is neither ordinary nor such a directed fork.

This packet excludes every twelve-point template with 126 ordinary triples and two holes. The combinatorial reduction uses the previously verified low-order caps. The final finite decision was completed by two independent exhaustive JavaScript searches.

## Low-order prerequisites

At ten vertices the ordinary caps with at most zero, one and two holes are 67, 69 and 70. The final strengthening to 70 is recorded in the W67 path

`research/math-fleet/workers/w67/runs/w67-712-r47483022840/computations/signed-twelve/low-endpoints/E71.md`

Its blob is 087f19e4f2bec18f1e1c49067f4d9e7a358de90f at commit 4721137379bee4104e0dbc12f79b0d9bd7b6c443. Its executable verifier is c9ffdbcbea9932df2f95ea8bd4ccb3794c562c53 and its E71/H2 log is b1143f35ba83a2a492d709c1a4cc9a2a4a301663. The earlier ten-point packet has tree c66aba0418ede2c1f4ef6f4fb96fcf480fcab80d.

At nine vertices, E-2H is at most 48. This is packet tree 2809793befe430531ad4b72ccc1a539b9d069ba1. In particular the caps at zero and one hole are 48 and 50.

Deletion averaging gives the eleven-point caps 92, 94 and 95 for at most zero, one and two holes. For two distinct holes meeting in t vertices, the sum of the ten-point caps is
70*11 - 6 - t = 764-t.
Division by eight gives 95. At one hole the corresponding sum is 3*67+8*69=753, giving 94. With no holes it is 11*67=737, giving 92.

## Reduction to the finite frontier

Let p_i be ordinary degree and h_i hole degree in a proposed E126/H2 twelve-point template. The preceding eleven-point caps imply p_i at least 31, 32 or 34 when h_i is 0, 1 or 2. Every p_i-h_i is at least 31 and their sum is 3*(126-2)=372. Equality forces the two holes to be disjoint, ordinary degree 32 at their six vertices, and ordinary degree 31 at the six other vertices.

Write the holes as {0,1,2} and {3,4,5}. The ordinary pair codegree c_ij is at most 7 within a hole, at most 5 between the two holes, and at most 6 on every remaining pair. Let delta_ij be the corresponding nonnegative integral deficit. At each hole vertex the sum of incident pair deficits is exactly one, since the cap sum is 65 and the actual pair sum is 64.

Deleting an entire hole leaves nine points with one hole and
E = 51 - sum(delta_ij over its three internal pairs).
The nine-point cap 50 forces this internal deficit sum to be at least one. The three incident deficit sums give twice the internal sum at most three, so it is exactly one. Relabel to arrange delta_01=delta_34=1.

Delete 0 and 3. Both holes disappear and c_03=5, giving a ten-point E67/H0 template U. For any of the six original hole-isolated vertices k, all deficits incident with 0 or 3 have already been used internally. Therefore c_0k=c_3k=6 and
deg_U(k) = 31-6-6 + 1_{ordinary {0,3,k}} = 19 + 1_{ordinary {0,3,k}}.
The codegree c_03=5 forces at least one of these six indicators to vanish. Deleting that degree-19 vertex gives an E48/H0 nine-point parent.

## Complete finite decision

The retained 57 E48/H0 parents are reconstructed from the included pinned source. The maximum-deletion recursion starts with the unique three-edge graph on four vertices. Deletion averaging bounds ordinary counts at five and six by 7 and 14. Exhaustive augmentation excludes 24 edges at seven, giving the seven-point cap 23 and the eight-point cap 36. The replay also excludes every hole-free eight-point graph with 35 or 36 edges.

The full hole-free parent chain yields 364 E20 types on seven, 1017 E32 types on eight, 195 E33 types on eight, four E34 types on eight, and 57 E48 types on nine. Each maximum-deletion predecessor is included by the ordinary edge-count average.

The first decision uses the earlier exact directed-extension implementation with target 67 and hole budget zero. It enumerates all 110 row assignments of the 57 parents, including all admissible singleton and empty rows. The target imposes exactly 17 new forks. It examines 183480 incoming/outgoing choices and 154071 distinct candidate links. All fail ordinary tetrahedron-freeness.

The second implementation uses a dynamically selected next row and an independent complete row-domain search. It explores 5823326 nodes and finds exactly the same 110 assignments. It constructs every one of the 183480 candidate ten-point orientations explicitly, computes all 120 ordinary/fork decisions from the rows, and finds an ordinary tetrahedron in every candidate.

As controls, target 66 returns the included explicit admissible E66/H0 witness with 38 arcs. Target 68 reproduces the earlier negative census with 210210 incoming/outgoing choices and 185766 distinct links. Both the positive witness and all reconstructed parents pass direct ordinary and orientation checks.

The finite frontier is empty, completing the E126/H2 exclusion.

A further consequence is that every E67/H0 template on ten points has maximum nine-point deletion at most 47. Its ordinary degrees are therefore nine copies of 20 and one copy of 21.

## Reproduction and execution record

Run `node verify.js` to repeat both final searches and both controls. Run `node verify.js --rebuild` to also regenerate the complete parent roster from four points and compare it byte for byte with the retained input.

The recorded computation ran in the JavaScript V8 code-mode runtime during the native executor outage. The executed components and their exact outputs are retained in receipt.json. A native Node shell replay is pending executor recovery. This packet supplies a finite exhaustive computational certificate and an arithmetic reduction. Its Lean formalization remains a separate task.
