# Twelve holes in the four corners of an ordinary 35 by 35 board

Remove the middle row and column for counting. For every packing of the V pentomino, the four remaining 17 by 17 squares contain at least twelve uncovered cells in total. Tiles may cross the counting lines. A hypothetical packing with 242 tiles has fifteen holes, so at most three can lie on the middle cross. A packing with 241 tiles is supplied as a positive control.

Each corner has at least two holes and adjacent corners cannot both have two. If their sum is at most eleven, the only cases up to square symmetry fit (2,3;3,3) or (2,3;≤4,2). The complete list of two-hole corners has four members. The complete list of three-hole corners has 658. A placement witness for each list entry and a proof of exhaustiveness are included. Reflection splits the first board case into two boundary patterns. Those two full-board models and the second full-board model are all unsatisfiable. The encoding keeps mutual exclusions on all five cells of each candidate, including cross cells.

Use Python 3.11+, Node.js, and CaDiCaL 2.1.2. Put the files from this revision into a single directory and run `python -B regenerate.py /path/to/cadical`. It recreates the original six CNFs, generates LRAT, trims unused steps, compares the retained bytes and verifies all six certificates through the empty clause, using only standard libraries outside the SAT solver. The six retained step counts are 258, 10,415, 21,705, 138,536, 174,171, and 156,369. The geometry audit checks the corner placements, two edge controls, and two full 241-tile controls independently. The first two LRAT problems reproduce our previous nine-cell-corner-side and depth-twelve edge results.

The exact ordinary 35 by 35 packing number remains 241 or 242. The five square-symmetry classes with exactly twelve holes in the four corners did not settle within the recorded conflict limits.

Project and comparison links: [platform A214294](https://lefttosolve.com/p/oeis-a214294), [previous eleven-hole proof](https://gist.github.com/lania980/99df2a1600a8f2ee1d08107f7c9308e7/31c40730295d071255ce54ac42f055eb58896127).
