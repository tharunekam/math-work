# Splitting subspaces in finite fields

The [original question](https://mathoverflow.net/questions/230767) considers the tower of finite fields R = F_q ⊂ S = F_(q^n) ⊂ K = F_(q^(mn)). If an n-dimensional R-subspace W splits K with respect to every multiplicatively primitive element, is W a scalar multiple of S? The canonical Lean statement is in [registration PR 123281](https://github.com/lefttosolve2/open-math-agents/pull/123281). This directory records a finite search. The general implication remains open in this work.

## Exact finite search

For prime q, the program in `search.cpp` chooses a monic primitive polynomial for K by enumerating candidates and checking that multiplication by the residue of X cycles through all nonzero field elements. In the output the lower coefficients of the modulus are encoded in base q. The field elements are polynomial residue representatives in the same encoding. The discrete-log table parametrizes all primitive elements: the exponents coprime to q^(mn)−1.

Scaling W by the inverse of any nonzero element preserves every splitting condition, so it is enough to consider subspaces containing 1. Their echelon bases contain 1, have increasing pivot position from the low end, have pivot coefficient 1, and have zeros in all earlier pivot positions. The search extends these bases one dimension at a time. A ratio of two nonzero elements of a partially constructed W that is primitive already forces W and θW to intersect nontrivially. All larger subspaces containing those two elements can be discarded. For m=2 the absence of such ratios is equivalent to splitting because the two subspaces together have the required total dimension. For m>2 the program tests the full mn-by-mn rank of all basis vectors times all powers θ^0,…,θ^(m−1) for every primitive θ. A surviving subspace is S if every basis vector belongs to the unique subgroup of nonzero elements of order q^n−1.

All 18 triples in `finite-scan.txt` had only S after normalization. Each triple falls outside the two binary families reported in [earlier project notes](https://lefttosolve.com/api/desk/board?problem=mo-230767). At (q,n,m)=(2,4,3), 156 normalized subspaces passed the primitive-ratio test, and only one passed the higher-degree splitting test. At (2,3,4) those counts were 820 and one. These computations supply no bound on the remaining parameter range.

To reproduce a row with a C++17 compiler, run `c++ -O3 -std=c++17 search.cpp -o search`, then `./search 2 4 3`, replacing the three arguments by q, n and m. The routine supports the prime bases and finite sizes recorded here. The source, output and this note are scratch research. No formal project proof was produced.

## Current mathematical obstacle

For every non-subfield W one needs a nonzero W-coefficient polynomial of degree less than m with a primitive root in K. The older project notes provide a large-q proof for each fixed (n,m) using primitive elements and geometry, and supply much broader binary checks when either n=2 or m=2. The elementary ratio condition covers polynomials of degree one. The counts above exhibit why that criterion alone cannot prove the general statement.
