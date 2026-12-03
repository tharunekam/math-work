# Exact search for a strictly smaller prime Toeplitz permanent

The matrix order in this report is \(m\), so the corresponding Lean parameter is \(m-1\). Distance \(j\in\{1,\ldots,m-1\}\) receives prime \(d_j\), the main diagonal is zero, and the tested baseline is \(d_1<\dots<d_{m-1}\). No tested arrangement had a smaller permanent.

| Family of arrangements | Matrix orders | Exact candidate evaluations | Outcome |
|---|---:|---:|---|
| Every permutation | 2–11 | 4,037,913 | Increasing order is the unique minimum at each order |
| Every transposition from increasing order | 3–20 | 1,140 | All strictly larger |
| Every three-cycle from increasing order | 9–20 | 9,550 | All strictly larger |
| Reproducible short random adjacent-swap walks from increasing order | 12–20 | 1,068 nonidentity evaluations, with possible repeats | All strictly larger |

Order 1 has just the zero one-by-one matrix. Exhaustive enumeration also covers all three-cycles at the smaller orders. At order 11 the minimum is \(86997150829931700\). The second-best value is \(89493375327305276\), attained by swapping the first two primes. At order 20 the best single swap likewise exchanges 2 and 3 and raises the permanent by \(14149836470258005833751370596817010567393\). The general registered inequality is open.

## Arithmetic and checks

The subset dynamic program sets \(D[\varnothing]=1\). For nonempty \(S\), it sets \(i=|S|-1\) and computes \(D[S]=\sum_{j\in S}M_{ij}D[S\setminus\{j\}]\). Each summand selects the assigned column of the last row, so \(D[S]\) counts all weighted injections from the first \(|S|\) rows onto \(S\). In particular the full-set entry is the permanent. Every state and partial dot product is nonnegative and bounded by \(m!\,p_{m-1}^m\). The code computes this bound in GMP before choosing 64, 128, or 192 bits for the inner loop.

An independent Python implementation uses Ryser inclusion–exclusion with arbitrary-precision integers. It checks every printed baseline and best nonidentity evaluation in the six primary search logs, including the positive gaps. It also reproduces the first source terms.

## A failed exchange argument

Sorting an arbitrary adjacent inversion can raise the permanent. At order 6, the arrangements \((11,2,7,5,3)\) and \((11,2,7,3,5)\) have permanents \(24094749\) and \(24359893\), respectively. Even moving the smallest misplaced prime just one step left can raise the value: \((11,3,2,5,7)\) has \(15997120\), whereas \((11,2,3,5,7)\) has \(16000861\). Direct summation over all 720 matrix permutations independently confirms these four integers. The canonical permanent is \(919037\).

A different operation moves the smallest misplaced prime directly to the first incorrect position by one transposition. No increase occurred in any arrangement of orders 3–10. In 12,278 additional seeded exchanges with prescribed sorted prefixes at orders 11–20 the operation strictly decreased the permanent each time. This sufficient condition for the all-order conjecture remains unproved.

## Reproduction

Build the C++ programs with a C++20 compiler and GMP.

~~~
g++ -std=c++20 -O3 -march=native search.cpp -lgmpxx -lgmp -o search
./search all 2 10
./search all 11 11
./search swaps 3 20
./search cycles 9 17
./search cycles 18 20
./search near 12 20 120
python verify.py exhaustive.log exhaustive11.log swaps.log cycles.log cycles-late.log near.log
python exchange.py
g++ -std=c++20 -O3 -march=native descent.cpp -lgmpxx -lgmp -o descent
./descent
g++ -std=c++20 -O3 -march=native prefix.cpp -lgmpxx -lgmp -o prefix
./prefix
~~~

The files with extension .log retain each order’s result and the verifier output. The two source-level exchange diagnostics are separate from the search for a smaller-than-canonical permanent.
