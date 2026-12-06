# Sixteen-colour uniform score at most 757

For a tetrahedron-free oriented template, write E for the number of ordinary triples, A for its directed pairs and h for its exceptional missing triples without a fork. If d_i are the row outdegrees then E + Σ choose(d_i,2) + h = 560. The bound choose(d,2) ≥ 5d−15 gives E+5A+h≤800. Thus a score B=2E+A at least 758 forces E≥333. The ordinary finite census gives E≤335.

There are 958 ordinary E335 extremizers. Rechecking their full roster against the arc threshold 86 rules this case out. For E334, a score of 758 needs at least 90 arcs, forcing h≤16 and at most thirty blank pairs. The E218/H16 packet excludes this case by proving the hereditary fourteen-point bound 217, which rounds to 271 on fifteen points and 333 on sixteen. For E333, at least 92 arcs are needed. Delete extra arcs down to 92 if necessary. With 92 arcs there are 28 blanks and h≤7. The independent finite exception-shape computation removes the last case.

An explicit cyclic construction on colour classes of sizes 6, 5 and 5 gives 335 ordinary triples and 85 arcs, attaining score 755. The native finite interval is 755 through 757. The ordered uniform density is therefore at most 2271/4096.

Run `python3 verify_score.py`. The script checks the cyclic witness, reruns the E335 direction test and both E333 residual checkers, verifies integer fork capacity by a dynamic program over all degree-sum totals and checks both deletion roundings. Run the companion E334/H16 packet for the full ordinary and direction-search coverage. The unrestricted ordinary upper endpoint 335 is from native tree 79a9e93d1b5d2a382098cf1e61711e344dd2e60a, and the E335 roster coverage is recorded in its adjacent complete ordinary335 package. These are finite uniform results.
