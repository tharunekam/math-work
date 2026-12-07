# Vertex deletion witnesses for the sixteen-point H3 case

Every single-vertex deletion of the sixteen-point H3 instance has a coloring that satisfies its surviving fixed signs and all four-point packet constraints, has a false five-set, and has neither a true five-set nor a false six-set. It has neither requested joined pair. In particular, deleting any one of 0, 1, 14, or 15 preserves **all eight original fixed signs** and permits a counterexample on the remaining fifteen points.

This limits arguments that simply discard a point while retaining the restrictions that make sense on the remaining labels. A proof that eliminates a point can still use consequences of constraints involving that point. For a deletion that removes a fixed-sign vertex, only pins entirely contained in the surviving domain are asserted.

Each witness stores the 455 signs of the triples of the surviving vertices in lexicographic order. Read the hexadecimal integer as a string of 455 binary digits, padded with leading zeros. The first lexicographic triple is the most significant digit. The checker below reconstructs each coloring and tests the original geometric predicates by enumeration, independently of the SAT clauses and of the certificate generator.

Run `python3 verify_vertex_deletions.py` from any directory. The expected count is 16.
