# Coefficient-two block bound for all three-by-four types

All four reduced 3×4 bipartite SCC types satisfy the sharper inequality

    t₊³−(t−L)₊³ ≤ 3Σᵢpᵢ(t−Uᵢ)₊²+2M.

The classification and weighted sampling reduction are the same as in FOUR.md. This extends the square and 3×3 coefficient-two family to every SCC with at most three directional neighbourhood classes on one side and at most four on the other, including all independent twin blowups.

The checker starts with the usual coordinate-order triangulation of each unit cube. It then cuts these simplices along every actual truncation hyperplane Uᵢ=1. If a simplex has vertices of opposite signs for a wall, the intersection of one crossing edge with the wall splits the simplex into two. Recursion on the same wall ends when all its vertices are on one closed side. The algorithm then proceeds to the next wall. Every step partitions a closed simplex into two closed simplices with disjoint interiors. The independent fraction-only audit checks unit total volume on both sides, positivity of every leaf volume, the sign conditions at every vertex, and the exact root counts.

The resulting product counts are 5,120 for code 30, 6,950 for code 46, 7,504 for code 106, and 6,950 for code 60. Once the truncations are linear on each simplex, the tensor-polar formulas give the exact cubic on the corresponding product. The missing-face contribution is independently minimized over every inclusion-minimal cover for every coefficient. Longest-edge midpoint refinement supplies the remaining certificates. The selection of an edge uses floating-point distances, while every coefficient comparison, wall intersection, integer normalization and stopping certificate uses exact integer arithmetic. Every selected midpoint edge gives a valid partition, so the sign conclusion is independent of the edge-selection heuristic.

The four checks use 321,349, 72,073, 205,800 and 212,586 Bernstein leaves respectively, plus 144 short-mass leaves per case. The maximum refinement depths are 20, 14, 20 and 17. The checker caps the denominator of every normalized vertex at 2048. The resulting products and polar sums lie within signed 64-bit range, even at those refinement depths.

The complete process output, compiler command, source hashes and independent wall-volume audit are in the receipt. Run the following commands alongside the classification files.

    g++ -pipe -O2 -std=c++20 walls.cpp -o walls
    ./walls four.txt 0 2 23
    python audit_walls.py

The global component argument therefore retains

    5/9−D ≥ (3/4)V+(9/2)M

on the square, three-by-three and three-by-four families.
