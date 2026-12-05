# Concentration of the prime summands in every disjoint matching

Fix an input n and any list of its original representations p_i+F_(s_i)+F_(t_i)²=n whose s_i are pairwise distinct and whose t_i are pairwise distinct. Write D_i=n−p_i and order the shifts in nonincreasing order. The following conclusions are deterministic; no assumption on the density of representations enters them.

For any threshold 0<d≤n, every pair with D_i≥d uses either an ordinary index s with d/2≤F_s≤n or a squared index t with d/2≤F_t²≤n. Disjointness bounds the number of these pairs by the sum of the sizes of the two index intervals. The Fibonacci recurrence gives φ^(r−2)≤F_r≤φ^(r−1) for r≥2, where φ=(1+√5)/2. The first interval contains at most 2+log_φ(2n/d) indices, and the second contains at most 2+(1/2)log_φ(2n/d). Consequently

    #{i : D_i≥d} ≤ 4+(3/2)log_φ(2n/d),
    D_j ≤ 2n φ^(−2(j−4)/3).

For odd n the admissibility rule requires both Fibonacci values odd. The even Fibonacci values are exactly those with index divisible by 3. In any interval of K consecutive integers there are at most (2/3)K+2/3 integers not divisible by 3. Applying this to both index intervals improves the bound to 4+log_φ(2n/d) and D_j≤2n φ^(4−j).

Thus every matching of at least c log n representations has all but O_A(log log n) of its matched primes in [n−n/(log n)^A,n] for any fixed positive A. If one arranges a matching by restricting the index windows, as in UNIFORM-MOVING-ESCAPE.md, one may put c_η log n primes in the shorter interval [n−n^η,n] at each fixed η>0.

There is also a sum bound valid for every matching. If S and T are its largest ordinary and squared indices, sum the Fibonacci numbers and their squares to obtain

    ∑ D_i ≤ (F_(S+2)−1) + F_T F_(T+1) < 5n.

Indeed distinct indices prevent any term on each side from being counted twice, and F_(r+1) ≤ 2F_r for r≥2. As a consequence, on the positive-density input family for which all prime residuals are at least (1−δ)n with fixed 0<δ<1, every disjoint matching of m witnesses satisfies

    exp(−5/(1−δ)) n^m ≤ ∏ p_i ≤ n^m.

To see the lower bound, put x_i=D_i/n and use −log(1−x_i)≤x_i/(1−δ) for x_i≤δ. The product estimate measures the total prime deficit in the matching. The separate moving-line sieve excludes additional outlying witnesses that need not belong to the matching.
