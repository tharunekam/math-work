# Finite H4 of Erdős problem 28

Exact target: `Erdos28.erdos_28.R1.H1.R3.H1.R1.H4`. The following certificate proves a stronger finite statement.

> Let T⊆{0,…,328} contain 0 and 1, and suppose T+T covers every integer from 0 through 328. If |T|≥54, at least one sum of two elements of T has eight ordered representations.

The exhaustive enumeration previously reported by Borwein, Choi and Chu gives a maximum size of 41 under its prefix-coverage assumption. The present proof uses a finite inequality certificate with 329 rows of sixteen integers. It enumerates no candidate sets. An independent rational-rotation certificate is also available. These statements concern the finite H4 step. The root Erdős–Turán problem asks about arbitrarily high counts in infinite asymptotic bases.

## The exact reduction

Suppose S violates the conclusion of H4. Set T=S∩[0,328] and k=|T|. Every witness for a target n≤328 uses two summands ≤328, so T covers [0,328]. By the H4 assumptions, 0,1∈T and k≥54. Every sum from T lies in [0,656], and its count is at most the count from S, which is at most seven. These are all the assumptions used below.

Write r_s for the ordered count from T, s=0,…,656; d_h for the number of pairs with larger member minus smaller member equal to h, h=1,…,328. Counting ordered pairs and quadruples gives

    Σ r_s = k²,    Σ (r_s mod 2) = k,
    E := Σ r_s² = k² + 2 Σ d_h².

The second equality holds since the count is odd precisely at s=2a, a∈T, by swapping unequal summands. For the energy equality, a+b=c+d is equivalent over the integers to a−c=d−b. The zero difference occurs k times, and opposite differences have equal multiplicity. We also have r_s>0 for s≤328, r_s even at odd s, r_s≤s+1, r_s≤657−s, r_0=1, r_1=2, and r_2 odd. The two size bounds count the possible first summands in [0,328].

## Sum of squares

Let K=10000, t=101900, v=28770, w=−37740 and δ=8. The integer data file gives W_h for 0≤h≤328, L_s for 0≤s≤656, and a vector f_a∈ℤ¹⁶ for each a∈[0,328]. Its first check covers all 54,285 pairs 0≤b≤a≤328:

    f_a · f_b ≤ K ( W_{a−b} − t − L_{a+b} + δ ).

Symmetry extends this to all ordered pairs with the absolute difference. Sum over a,b∈T. The sum of dot products is the sum over coordinates of squares of the coordinate sums, hence nonnegative. Separating the diagonal and counting by difference and sum gives

    2 Σ_{h≥1} W_h d_h ≥ (t−δ) k² − W_0 k + Σ_s L_s r_s.                 (1)

This inequality can be used directly from the signed integer data. Its validity does not require any trigonometric approximation.

For h≥1 set C_h=max_{j≥0, integer}(W_h j−K j²). The maximum occurs at j=max(0,⌊(W_h+K)/(2K)⌋), as is seen by subtracting consecutive terms of the quadratic. The script checks the bracketing inequalities. Therefore Kd_h² ≥ W_h d_h−C_h, and (1) gives

    K E ≥ (K+t−δ) k² − W_0 k + Σ_s L_s r_s − 2 Σ_h C_h.                (2)

For each s let b_s be the minimum of

    K(6r+7(r mod 2)−r²) + (L_s−v)r − w(r mod 2)

over r∈{0,…,7} that satisfy the parity, interval, endpoint and coverage constraints on r_s derived above. Because r_s is such a value, summing yields

    Σ_s L_s r_s − K E ≥ (v−6K)k² + (w−7K)k + Σ_s b_s.                  (3)

The verified integers are W_0=212850, Σ_h C_h=74990435, and Σ_s b_s=−67101773. Combining (2) and (3) eliminates the energy and all representation counts:

    0 ≥ 80662 k² − 320590 k − 217082643.

At k=54 the right-hand side is 815889. Its increment from 54 to k≥54 equals (k−54)(80662(k+54)−320590) and is nonnegative. This contradiction proves the finite claim and hence the exact H4 statement.

## Verification and attribution

Run `python verify_gram.py` in the directory containing `integer-gram.json`. The verification uses integer addition, multiplication, comparison and division. It checks every pair, every admissible scalar case, both table sums, and the concluding sign. Individual Lean lemmas and their exact native receipts live in the worker research branches. The official H4 checker is a separate verification obligation.

The data were found by comparing squared Fourier amplitudes to real and imaginary Fourier coefficients of the ordered sum counts. Only the integer tables and the displayed inequalities are required to reproduce the proof. For the earlier exhaustive computation see [Borwein, Choi and Chu, An old conjecture of Erdős–Turán on additive bases](https://www.sfu.ca/~schoia/paper/erdos.pdf).
