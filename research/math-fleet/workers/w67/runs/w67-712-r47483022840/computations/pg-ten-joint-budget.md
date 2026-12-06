# Ten-defect joint-cap budget; clean replay of the nine-defect bound

Let d=10, with 42 retained PG triples. At total <=69, e+p<=27, where e counts noncollinear old triples and p counts link pairs. Since all 234 four-caps must contain one of those triples or pairs, 234<=4e+18p, hence 14e<=252 and e<=18. If e=18 then p<=9; if e=17 then p<=10; if e=16 then p<=11. The three respective joint cap exclusions below rule these cases out: padding each family to the specified distinct pair and triple counts preserves cap coverage. Thus e<=15. This is a necessary condition for the ten-defect case, not its complete exclusion.

The unchanged joint cap search (source blob 022863b4e8abb9fd6113ee4ced6c13d7dbc73088) fixes pair 0 by projective transitivity, enumerates increasing pair indices, and prunes by the sum of the smallest current overlap costs. The cap slack is 18p+4e-234. For a terminal pair family, the sum of the e largest residual gains bounds coverage by e distinct triples. If that bound passes, exact recursion chooses an uncovered cap and branches on every extra triple containing it, removing the covered rows. A chosen triple has zero residual gain and cannot be selected again. All prunes are monotone upper or lower bounds as appropriate. See pg-nine-joint-budget.md for the earlier search argument.

The new symmetry pruning enumerates all 3^9 matrices over F3, discards singular matrices, and normalizes their action on the 13 projective points. The 144 invertible matrices preserving pair 0 induce its stabilizer (two scalar representatives per projectivity). For any feasible family containing pair 0, choose its lexicographically least sorted image under this stabilizer. Its second index must be the minimum in its own orbit: otherwise a stabilizer element moves that index to a smaller nonzero index and the sorted family is lexicographically smaller. Thus at depth one it is sound to branch only on the six second-index representatives 1,3,23,24,42,45. The overlap histogram still uses ALL remaining viable candidates, not only representatives; subsequent choices are unrestricted except for the existing increasing-index and overlap constraints. This establishes completeness without an assumption on the shape of the pair graph.

## Actual native receipts

Compiler g++ (Debian 14.2.0-19) 14.2.0. Both builds used g++ -O3 -march=native -std=c++17. Both compile exits 0. Commands and execution exits:
- timeout 70 ./joint 11 15 > replay.stdout : exit 0. Exact previous stdout blob 88ea086d67517d9082ca52a8ac20d11b46943950 and SHA-256 696b77bb31c42e255e0c63bfc70e917667d5447c89a9e0400d30e6759f2dc0ad match the replay. This closes the unobserved child exit issue for that source and input, not the Lean registration.
- timeout 65 ./joint 9 18 > 9-18.stdout : exit 0, 281 nodes, no terminal pair family.
- timeout 65 ./joint 10 17 > 10-17.stdout : exit 0, 4,570,904 nodes, all 3,600 terminal families rejected by gain bound.
- The unreduced 11 16 attempt was interrupted by the outer command wrapper with empty stdout and no observed child exit; it contributes no exclusion.
- timeout 30 ./joint-sym 11 15 > sym-11-15.stdout 2>sym-11-15.stderr : exit 0, 29,288,662 nodes, all 65,200 terminal families rejected.
- timeout 80 ./joint-sym 11 16 > sym-11-16.stdout 2>sym-11-16.stderr : exit 0, 136,879,827 nodes, 1,443,461 terminal pair families, 1,443,805 extra-search calls, no solution.

Original source SHA-256 52b7fafbe99be2cafdd5966a9cfa7463847b00e27fc136239735e7ef449e2653. Symmetry source w67_pg_joint_cap_sym.cpp, Git blob 71f8c5e369c917992de8bbc0727d724be30adcea, SHA-256 489f122ffc188dbc41847fd32dbe5acdc271984646f84e9a28bfd768a1c0c089; read back from commit 8a00b7b2f7a22dd2389bfdecb911b908d5408a22 and matched to executed bytes.

| Archived stream | Git blob | SHA-256 |
|---|---|---|
| pg-ten-joint-9-18.stdout | dd65125ed77079fb478c3bc7ad0064bae8ebe842 | dbc8e51b461477053b719e2fdda917d4f7c1051ca826e302df769689883f6959 |
| pg-ten-joint-10-17.stdout | 56f43708fd0fcd8451a29b0f320c19bb21a3edf6 | 38104d3e7fc33fcb3bd7b414f6559742619427baf6f2864a600159f2d8404d88 |
| pg-ten-joint-11-16.stdout | fbdb336fbc543d120d3b5984590acd77aa012260 | c78316392406c0ad0ccf5e7dd9dd1b3909e9aa60d5910a15fcccd231038483ea |
| pg-joint-sym-11-15.stdout | 23e5f4ccfb1ef03f016a47aa238727fac95fd77a | 9bab5c9bb47b8de54ac771cc12f0baba8cf48be879e211fa747d445f1249e2d1 |
| pg-joint-sym.stderr (both reduced runs) | 7652a572ff443ee56e7f457c7e45f38128d657fb | 2f699ec8bf31201126be31f140f4557e4eed56096892b0383b850322cf7a4104 |

All new archived stream blobs independently matched the executed files. No native search is a kernel axiom audit. Next: conservative six-subset screen at budget 15, then exact hereditary extension to size ten and residual-link exclusion. No unrestricted bound, explicit limiting density, or root is claimed.
