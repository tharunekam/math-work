# Eleven-defect joint-cap budget

Suppose a 14-point five-cover retains exactly 41 of the 52 PG triples. Write e for the old noncollinear extras and p for the link pairs. If total <=69, then e+p<=28. Cap incidence gives 234<=4e+18p, hence 14e<=270 and e<=19. The corners with e>=17 are (e=19,p<=9), (e=18,p<=10), (e=17,p<=11). The three new exhaustive joint-cap exclusions at (p,e)=(9,19),(10,18),(11,17) rule these out by padding to the specified distinct pair and triple counts. Thus e<=16. This is a necessary condition, not complete exclusion at eleven defects.

The first two runs use the unchanged verified native source w67_pg_joint_cap_sym.cpp. For the larger corner we added canonical-prefix pruning at prefix lengths three and four. By pair transitivity any nonempty feasible pair family has an image containing pair 0. Choose its lexicographically least sorted image under the stabilizer of pair 0. For any prefix A of this representative and any stabilizer element g, the sorted first |A| elements of the full image are lexicographically no greater than the sorted image of A: the latter is a subset of the former full image, and order statistics are monotone under inclusion. Therefore if sorted g(A) is strictly smaller than A, the full image is strictly smaller than the chosen representative, a contradiction. The new prune tests this necessary property over all 72 distinct induced stabilizer permutations. The existing second-index orbit prune, monotone overlap bound, residual top-gain bound and complete residual triple branching are unchanged. No resource cutoff was hit. This proof of completeness does not assume that a lex-minimal prefix alone has a feasible extension.

## Native receipts

Compiler g++ (Debian 14.2.0-19) 14.2.0. Commands: g++ -O3 -march=native -std=c++17 w67_pg_joint_cap_sym.cpp -o joint; g++ -O3 -march=native -std=c++17 w67_pg_joint_cap_prefix.cpp -o joint-prefix. Both compilation exits 0. Runs: timeout 35 ./joint 9 19; timeout 35 ./joint 10 18; timeout 80 ./joint-prefix 11 17. All three execution exits 0. Exact stdout and stderr separately archived. Source and streams compared to executed Git blob hashes.

| File | Git blob | SHA-256 |
|---|---|---|
| w67_pg_joint_cap_sym.cpp | 71f8c5e369c917992de8bbc0727d724be30adcea | 489f122ffc188dbc41847fd32dbe5acdc271984646f84e9a28bfd768a1c0c089 |
| w67_pg_joint_cap_prefix.cpp | 4e016aaad2472414b7896cf9178853fc645c774b | 6bede852315764c7d72c85902d6057c233cded67030d652b4fcc2063affbf597 |
| pg-eleven-joint-9-19.stdout | ed3e59a32eef9c63c413487589e2b9749289ca56 | bf845d2519fbfaaae77ca2b653a66c940d998b90c38318f92299fbeadabb421e |
| pg-eleven-joint-10-18.stdout | d3e827dd364b3f7ba1d07a56e6b24daa3617d788 | 14ea79cb8bc0c36718ac3d6c7214f9bc3a7cd2bece8d0f7d38bff5b2f8336a25 |
| pg-eleven-joint-11-17.stdout | 151792707b881d5f3f42d8ab8dad91387853c827 | 76d3ceede0c8941d8090596623cd1139c3bda5f5e7f3b37001b2b4840180fb35 |
| pg-eleven-joint.stderr (identical in all runs) | 7652a572ff443ee56e7f457c7e45f38128d657fb | 2f699ec8bf31201126be31f140f4557e4eed56096892b0383b850322cf7a4104 |

The largest run completed 95,895,962 prefix calls and rejected all 7,956,953 terminal pair families. Next: budget-16 conservative hereditary classification and exact residual-link exclusions. Native finite exclusions remain to be kernel registered; neither an unrestricted covering bound nor the limiting density/root follows yet.
