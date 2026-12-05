# Every column subset on five physical eleven-row families

Fix any of the five families of eleven oriented four-sets recorded below, on any finite enlargement of its vertex set. For every available collection of five-sets, if its signed boundary columns span all eleven integer coordinates, some eleven of the available columns have determinant ±1. The proof covers every choice of columns, including choices omitting the determinant-five configuration that originally produced the row family.

There are two kinds of nonzero columns. A five-set containing at least two of the rows is their union, so it is contained in the union of all eleven rows. All remaining nonzero columns are single coordinate units up to sign. A single new vertex permits realizing all eleven possible unit directions. Repeated or sign-reversed copies do not change the column lattice or the existence of a unit minor. It suffices to examine every subset of the eleven unit directions together with all physical columns of degree at least two.

The program expands each full minor along its selected nontrivial columns after deleting the identity pivots, using the actual oriented incidences. A subset transform then records both the gcd of the available full minors and whether that collection contains a unit minor. Smith normal form identifies gcd one with integral surjectivity. The five labeled runs inspect 37,748,736 subsets in total. Every one of the 9,401,739 integrally surjective subsets contains a unit. No pairwise inequivalence of the five input row families is needed. The same determinant argument applies after permuting ground vertices and independently reorienting coordinates.

The commands were `g++ -O3 -std=c++20 -Wall -Wextra -Werror all_column_subsets.cpp -o all_column_subsets` and `./all_column_subsets` with the five displayed row lists as standard input. Both exited zero. Index −1 in the output denotes a subset containing a unit. Index 0 means deficient rank. A positive index is the joint gcd for a full-rank subset without a unit. [Source](https://github.com/tharunekam/math-work/blob/1354b2de9a38ce10f081c7ca926c2ab82f2c6b8f/research/lefttosolve/mo-364725/middle-order-eleven/all_column_subsets.cpp)

```text
rows 153 170 180 184 198 201 202 209 212 226 228
nontrivial_chambers 244 234 230 217 214 213 206 203 188 186 185
absolute_full_minors 0=632447 1=71873 2=1060 3=48 4=3 5=1
column_subsets_by_index -1=937155 0=3254505 2=2576 3=64 4=3 5=1
rows 154 172 177 184 198 202 204 209 212 225 226
nontrivial_chambers 241 236 234 230 227 220 218 214 213 206 188 186 185
absolute_full_minors 0=2310410 1=183921 2=1755 3=54 4=3 5=1
column_subsets_by_index -1=4782742 0=11989442 2=4955 3=73 4=3 5=1
rows 312 337 356 368 394 401 408 420 424 450 452
nontrivial_chambers 484 465 458 454 440 428 426 410 409 376 372 369
absolute_full_minors 0=1250097 1=100763 2=1180 3=35 4=2 5=1
column_subsets_by_index -1=2008036 0=6376859 2=3659 3=51 4=2 5=1
rows 92 106 108 166 177 180 202 209 216 225 226
nontrivial_chambers 241 234 230 227 220 218 217 182 181 124 110
absolute_full_minors 0=649829 1=54838 2=737 3=26 4=1 5=1
column_subsets_by_index -1=836903 0=3355123 2=2236 3=40 4=1 5=1
rows 177 209 216 330 354 356 408 420 432 452 456
nontrivial_chambers 484 472 460 458 440 436 433 362 358 241 217
absolute_full_minors 0=649829 1=54838 2=737 3=26 4=1 5=1
column_subsets_by_index -1=836903 0=3355123 2=2236 3=40 4=1 5=1
```
