# A second exact test for the four-cycle divisor ratios

For a fixed quartet, put K=L+H. With r the signed ratio of the two products of root sums, the exact square test is U²=K/(r−1)−L/r. For reduced r=m/n with |m| dividing |L| and n dividing |H|, the signed integer d=Hr ranges over the positive and negative divisors of |LH| exactly once: the valuation of d at every prime ranges from zero to its valuation in |LH|. The test has the integral form

    [H r(r−1) U]² = d(d−H)(d+L).

The three zero cases are excluded by the distinct columns and nonzero root sums. A nonzero perfect square on the right is necessary and sufficient for the original rational-square sieve. Recover r=d/H, then the row from the quadratic in (A+B)². This separates the arithmetic filter from the reconstruction and permits a second implementation using divisor bitsets and exact integer square roots.

For each odd prime not dividing LH(L+H), the Python driver builds the allowed values of d modulo that prime. Several small primes may be combined in one modulus while preserving a common sign choice for that group. Modular zero is accepted in these preliminary filters. Every final positive and negative survivor is tested in the original integer cubic. The divisor bitset engine checks the complete Cartesian product of its two partial divisor lists. On catalogue table 2 this implementation reproduced all 45 plan counts, all 2,860 signed square survivors, all four known rows, and zero additional rows, previously checked independently by the fixed-width and GMP sum/difference engines. The different traversal order may change the output stream hash.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror norm_divisor_sieve.cpp -lgmpxx -lgmp -o norm-divisors
    python3 cycle_ratios.py --table 2 --seeds ../../rational-fifth-row/seeds.json --engine ./cubic_ratio_engine.py --output table2-cubic.json
