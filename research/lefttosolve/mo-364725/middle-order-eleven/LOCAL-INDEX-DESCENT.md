# Direct determinant descent on the five physical eleven-row families

For every nonsingular square selection of index above one on these five row families, adding any genuine chamber outside the selected lattice permits replacing one selected chamber with an actual chamber of strictly smaller nonzero index. This gives a constructive proof for arbitrary surjective subfamilies on these rows. Start with any nonsingular basis. If its lattice is proper, some available chamber is outside it, and positive determinant magnitude strictly decreases. Finite descent ends at magnitude one.

For an available new column b, the gcd of the old determinant and all replacement determinants is the index of the enlarged lattice on B and b. Equality with the old index is equivalent to b belonging to the old lattice. Here the audit tests every old basis against every possible extra column up to duplicate signed unit directions. It computes all basis determinants from scratch by Bareiss elimination on the nonidentity block. Its complete nonzero determinant histograms agree with the independent Laplace computation. There were 67,247 replacement tests, including 45,998 strict lattice enlargements. Each had a strictly smaller available determinant, and 45,961 gave a unit in one exchange. No search cutoff or unreported outcomes occur.

Compile with `g++ -std=c++20 -O3 -Wall -Wextra -Werror local_index_descent.cpp -o local_index_descent` and run `./local_index_descent` on the following five row lists. Compile and run both returned zero. [Source](https://github.com/tharunekam/math-work/blob/23f85aaf216e156dbcebcbbd5c1468c936dd418f/research/lefttosolve/mo-364725/middle-order-eleven/local_index_descent.cpp)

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
