# Cyclic diagonal ratios in the eight-distance endpoint search

Let a,b,c,d be the positive sides in cyclic order, e=AC and f=BD. The supplementary-angle cosine laws give e²(ab+cd)=(ac+bd)(ad+bc). Ptolemy gives ef=ac+bd. Thus e(ab+cd)=f(ad+bc) and (e−f)(ab+cd)=f(a−c)(d−b), including equality. The physical half-angle proof and explicit axiom queries are in geometry/CyclicDiagonal.lean.

For each ordered rank sextuple the checker imposes the general planar rank catalogue, quadratic Ptolemy and the sign identity. It then expands e(ab+cd)−f(ad+bc) in the 120 cubic monomials of eight positive ordinary length gaps. A nonzero row of one sign excludes that sextuple. For C=13 exactly 37,465 patterns pass the comparison and 25,537 pass the cubic. The independent test of the sign rule on all 194,580 ordered positive angular gap compositions of orders 4 through 48 had zero failures.

Replay with `node cyclic_diagonal_catalogue.js thirteen-absolute-quartets.hex twelve-cyclic-diagonal.hex`. The two twelve-six-cover JSON files retain complete per-rule counts and positive frontier counts. None of these thirty graphs was excluded by a bounded prefix at 450 or 180 nodes.
