# Overlapping pair switches

For an ordered list of distinct vertices, let each triple start with a template bit. Flipping the bits of any graph on the same vertices toggles each triple by the parity of its three graph edges. Every edge occurs twice among the four faces of a tetrahedron. The XOR of the four triple colours therefore survives all graph switches. A six-set containing an odd tetrahedron cannot become monochromatic under any switch.

The scripts specialize the template to a translation-invariant colouring on the cyclic group of order N. They group triples and k-sets into translation orbits; the verification routine independently expands all actual triples, enumerates all four-faces, and tests every labeled k-set. The parity matrix for a k-set needs only four-faces through one chosen anchor, since XOR of the five tetrahedra in any five vertices vanishes.

For (N,k)=(19,6) and (23,6), the second template drawn with seed 161 left no compatible six-set. For (31,6), exact single-bit descent reduced the number of compatible six-sets through 2294, 1395, 775, 434, 217, 124, 31 and 0. The witness has 16,678 odd tetrahedra. Direct enumeration tested all 736,281 six-sets. This is a finite test of a constrained construction. Each output includes every orbit needed to reconstruct its template.

Reproduce with Python 3 using:

    python cyclic_cocycle.py 19 6 --seed 161
    python cyclic_cocycle.py 23 6 --seed 161 --tries 90
    python improve.py 31 6 --seed 161 --steps 15 --restarts 3

The random linear ensemble has a rank obstruction (see the accompanying audit). Progress toward the root requires a family of explicit or nonlinear constructions on growing hosts for which log(N)/k² is unbounded, or a uniform upper bound proving the other classification. No such family follows from these finite witnesses.
