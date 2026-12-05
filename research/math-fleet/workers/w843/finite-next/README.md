# Primorial cutoff 67

One residue for each prime through 67 covers the interval [1,151]. No assignment covers [1,152]. Thus the maximum covered length is 151 for every prime cutoff from 67 through 70. The same witness gives consecutive reduced residues 5274560057576027202018977 and 5274560057576027202019129 modulo 7858321551080267055879090.

The C++ search branches over every row covering at least two surviving sites; the remaining branch reserves that modulus for a single site. Once all remaining sites can be assigned distinct available moduli, it returns a cover. Otherwise the sum of the individual remaining capacities gives a safe pruning bound. It reconstructs and verifies every returned residue assignment. For the cutoff-61 regression, all 30 node counts agree with the separate JavaScript implementation.

The independent generator uses HiGHS dual simplex to propose nonnegative integer weights. The proof uses only integer operations. On a branch with fixed residues, sum the weights of the surviving sites. For each free prime, take the largest weight of any one residue class. Whenever total weight strictly exceeds the sum of these maxima, no assignment closes that branch. The stored proof uses 145 weighted leaves, 19 complete residue splits and 149 split arms. The smallest strict margin is 1. Reflection of [1,152] exchanges the two parity classes. The independent C++ traversal checked all 30 initial profiles in 335206 nodes. These calculations establish a finite value and do not resolve the asymptotic prize problem.

Reproduction from this directory:

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror reserve_search.cpp -o reserve_search
./reserve_search 67 152 all > 67-upper.txt
./reserve_search 67 151 first > 67-lower.txt
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I weighted_tree.py 67 152 certificate67.json
python3 -I replay.py certificate67.json 67-upper.txt 67-lower.txt
```

Different LP implementations may choose different valid rational proposals. The checker validates all stored integer data without SciPy. The certificate SHA-256 is c906fdd24be02907ed73a9e62b2c8cad53b9b3243506d7dc4eb837dc65b0fd74. The original finite-67 artifact has no Lean receipt at this checkpoint.
