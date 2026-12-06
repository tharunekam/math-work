# All 34,458 ordinary 219-edge classes on fourteen vertices

A largest single deletion of a fourteen-vertex family of 219 ordinary triples contains at least the ceiling of 219·11/14, which is 173. The established ordinary thirteen-vertex cap is 174. Its complete rosters contain 13,577 and 138 types at 173 and 174 edges. All class names are lexical binary words on triples in ascending order. The bytewise hash for the source 173-edge roster and the Git hashes for every input are supplied.

Extend a maximum-size deletion by its new vertex link, enforcing that the restored vertex has minimum ordinary degree. A link containing all three pairs of an old ordinary triple would close a tetrahedron. The unmodified predecessor enumerator exhausts every admissible neighbourhood, emits each labelled extension, and logs the ordinary search nodes. It visited 883,336,537 nodes and emitted 219,034 words. The independent C++ classifier compares potential isomorphisms by an actual vertex permutation, checking every triple as its third vertex is assigned. The 219,034 words yield exactly 34,458 classes, whose uncompressed SHA-256 is d1f4d0716f0197c0eef3e3d341afa32edb072789a7112f8ad6edc1242c50143d.

The degree and pair-codegree vertex invariants in the classifier only restrict its candidate list. The terminal isomorphism check compares all ordinary triples. Neither the enumerator nor the isomorphism classifier takes a target fourteen-vertex roster as input.

Run `python3 verify219.py` on a writable checkout with Python 3.10+ and a C11/C++17 compiler. The script recompiles both solvers and regenerates every input-batch count, every output-batch digest, and the complete normalized roster. The packaged native census has no direction or limiting-density conclusion.
