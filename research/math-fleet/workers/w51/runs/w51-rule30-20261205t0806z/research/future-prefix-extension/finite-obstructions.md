# Sparse finite obstructions for the original R2 equations

An obstruction at clock p is an integer whose binary digits form the initial western half of an actual Rule 30 trajectory, driven by some nonzero p-periodic word, that obeys the black-time law at every time. The word and trajectory may depend on the seed. The conjunction of Hee-San’s original H1 and H2 is equivalent to the absence of all such integers for all positive p. Finite support is equivalent to representing the row by a natural number.

Let C(p,N) count the obstruction integers s<N. If N≤2^(mp), then (2^m)^p+C(p,N)≤(2^m+1)^p. Distinct seeds project to distinct initial mp-bit prefixes. An all-time obstruction must miss its chosen word in this finite window. Applying the exact word–row count for the empty prescribed prefix bounds the number of candidates.

For every p≥1 and N≥1, the resulting power bound is

    C(p,N)^p ≤ (p · 3^(p−1))^p · N^(p−1).

In particular the finite all-time obstructions have natural density zero for each fixed clock. The Lean declaration uses integer quantifiers: for every reciprocal R, there is a threshold after which R·C(p,N)≤N for every N. All word rotations are included, and a word’s least period may divide p. These quantifiers permit a sparse exceptional set and do not discharge H1 or H2 for every initial row.

A separate physical census exhausts all 4,096 initial seeds and every nonzero word of each period 1 through 9. The maximal first witness ages, by period, are 13, 30, 29, 39, 53, 79, 68, 95, 108. The two latest period-nine witnesses first occur at time 108. Each seed is padded by infinitely many white bits, exactly as in R2. There are 4,149,248 word–seed pairs, 1,294,483 interval-bound checks and 200,695,280 physical packed cell updates. The finite results here are executable computations. The separate formal source proves the general inequalities and awaits its stock verdict.
