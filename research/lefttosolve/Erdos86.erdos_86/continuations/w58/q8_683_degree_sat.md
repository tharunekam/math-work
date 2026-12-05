# A bounded Q8 witness search with 683 edges and degrees five or six

`q8_683_degree_sat.py` gives the 1,024 edge variables in axis-major order, followed by high-degree flags and sorting-network variables. For each of the 1,792 squares a negative clause excludes all four sides being present. A possible 683-edge graph in this degree class has an empty square by the signed degree identity in `q8_vacancy683.md`. A cube automorphism sends it to the square on vertices 0, 1, 2 and 3. Four negative units impose this choice.

The degree clauses keep at least five and at most six of each vertex's eight incident edges. Each high flag is equivalent to degree six. Every edge has one endpoint in each parity shore, so precisely 43 of the 128 vertices in each shore must have degree six to reach (5\cdot128+43=683). Two Boolean sorting networks enforce these counts. The comparators encode the equivalences of the high output with OR and the low output with AND. Permuting the six directions outside the marked square sorts their four-bit columns of incidences at its vertices. The input uses this symmetry to require descending column order.

The resulting DIMACS contains 8,448 variables and 65,376 clauses in 1,317,018 bytes. The bounded runner checks every clause of a returned model, then reconstructs the graph and directly checks its size, degrees, prescribed vacancy and all squares. It deletes its temporary DIMACS after the run. Replay with CaDiCaL 2.1.3 using

```sh
python3 -B q8_683_degree_sat.py /path/to/cadical
```

`q8_683_degree_sat.json` records the exact flags, binary and formula hashes, resource ceilings, solver output status and measured search statistics. The bounded run reached its conflict budget. CaDiCaL reported 150,007 conflicts, 242,286 decisions and 36,649,280 propagations, then exited with code zero after 52.594 seconds elapsed. It returned no model or UNSAT certificate.
