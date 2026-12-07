# A sharp ordered-triple theorem on fifteen vertices

Let each increasing triple of a totally ordered set of fifteen vertices have one of two colors. A monochromatic path through four vertices has its two consecutive triples of the same color. A monochromatic path through five vertices has three consecutive triples of the same color.

There is a monochromatic path through five vertices, or there are two monochromatic paths through four vertices of opposite colors with the same first and last vertices. The local four-sign packet hypothesis in the registered Erdős 107 step can be dropped entirely. The 14-vertex construction in `../structure/fourteen.py` satisfies the stronger original packet rules and avoids both alternatives. Fifteen is therefore sharp even for arbitrary triple colorings.

## Certificate

A hypothetical counterexample gives 455 triple variables and 78 ordered endpoint flags. For each increasing quadruple, a pair of positive consecutive triples forces its flag true and a pair of negative consecutive triples forces it false. Each increasing quintuple forbids both monochromatic consecutive-triple patterns. The two colors and flags may all be complemented, so the first triple may be fixed true. These are the only clauses. There are 2,730 endpoint clauses, 6,006 five-vertex clauses and one symmetry unit, totalling 8,737.

With those 8,737 clauses as input the certificate derives the empty clause at position 18,464. There are 9,727 derived clauses, 250,373 cited parents and 2,253 weakening literals. Every intermediate resolution was checked for a unique complementary pair and each weakening only adds literals. Reaching the empty clause contradicts the existence of any assignment to the triple and endpoint variables.

The separate Python verifier reconstructs all input clauses from the mathematical statement. From this directory run `python3 packet_free.py`. To regenerate the learned clauses and parent references from scratch run `node solve.cjs 15 --fix --small --no-packets`. The numerical witness for the smaller original Lean submission remains the 5,484-row proof using the packet rules. A kernel verdict for the new relaxed statement has not been obtained.
