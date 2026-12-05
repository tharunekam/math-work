# Unit selection survives every row subset and common simplex join

Choose any subfamily of any of the five eleven-row families, retain an arbitrary choice of genuine higher simplex columns, and allow any extra ground vertices. If these projected columns generate their whole integral coordinate lattice, some of them form a basis. One may also join every row with a common fixed simplex on new vertices in any dimension.

For the proof, adjoin one fresh-vertex singleton pivot for every row omitted from the original eleven. This embeds a nonsingular square selection on the remaining rows as a full eleven-row square of the same absolute determinant, after arranging the newly prescribed pivots first. Its lattice consists exactly of the full vectors whose projection belongs to the smaller selected lattice. A new column is outside the full lattice exactly when its projection is outside the smaller lattice.

The direct determinant verifier now requires the reducing exchange to keep **every selected singleton column**. This includes the newly prescribed pivots, and may include others used by the smaller basis. For each nonunit square and new column it recomputes the gcd using only exchanges that retain all selected singletons, checks that it equals the unrestricted enlarged index, and searches for a smaller positive determinant using only those exchanges. All 45,998 strict enlargements pass, including 45,961 direct unit moves. Projection therefore gives a strictly decreasing sequence of actual basis exchanges on any desired subfamily. If the projected input spans integrally, a nonunit square must have an available column outside its lattice. At determinant one the process ends. The zero-row case has the empty basis.

For a common disjoint simplex K, all cofaces of K∪r supporting any retained row contain K. Relabel the ground so the common vertices precede all other vertices. Deleting a noncommon vertex then multiplies every old incidence by the same sign (−1)^|K|. Relabeling and reorienting simplices only changes individual column and row signs. Thus the full classification descends and ascends along common joins and allows arbitrary enlarged vertex sets.

Apply `preserve-singletons.patch` in the directory containing `local_index_descent.cpp`. The original SHA-256 is `a56db28e686ae945d8f3bf9410fe24c7d36f20823da2f599464130b3bb45d99c` and the resulting SHA-256 is `d0bcd732c73f6d3c2e7d2e62263e6f17e1b9cdcc134fc2ca13afaba8fa572b54`. Compilation with `g++ -pipe -std=c++20 -O3 -Wall -Wextra -Werror` and replay on the same five inputs returned zero. The independent gcd-equality assertions and every restricted descent passed. [Source patch](https://github.com/tharunekam/math-work/blob/6fb750c0470433d8f3eea15a888314b8025e3569/research/lefttosolve/mo-364725/middle-order-eleven/preserve-singletons.patch)

```text
rows 153 170 180 184 198 201 202 209 212 226 228
bases 0=632447 1=71873 2=1060 3=48 4=3 5=1
replacement_tests 12232 same_lattice 3625 smaller 8607 directly_unit 8598 failed_descent 0
rows 154 172 177 184 198 202 204 209 212 225 226
bases 0=2310410 1=183921 2=1755 3=54 4=3 5=1
replacement_tests 23569 same_lattice 6768 smaller 16801 directly_unit 16790 failed_descent 0
rows 312 337 356 368 394 401 408 420 424 450 452
bases 0=1250097 1=100763 2=1180 3=35 4=2 5=1
replacement_tests 14616 same_lattice 4896 smaller 9720 directly_unit 9713 failed_descent 0
rows 92 106 108 166 177 180 202 209 216 225 226
bases 0=649829 1=54838 2=737 3=26 4=1 5=1
replacement_tests 8415 same_lattice 2980 smaller 5435 directly_unit 5430 failed_descent 0
rows 177 209 216 330 354 356 408 420 432 452 456
bases 0=649829 1=54838 2=737 3=26 4=1 5=1
replacement_tests 8415 same_lattice 2980 smaller 5435 directly_unit 5430 failed_descent 0
```
