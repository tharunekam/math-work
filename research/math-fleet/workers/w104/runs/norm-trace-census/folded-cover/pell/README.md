# Exact smooth-neighbor checks for folded covers

For $S=\{2,3,5,11\}$ there are 22 integers $k>1$ for which both $k-1$ and $k+1$ have every prime divisor in $S$. Their largest member is 485. For $S=\{2,3,5\}$ there are 13 and the largest is 161. Neither set has any multiple of $13\cdot17=221$.

The JSON records every squarefree radicand, fundamental unit, prime rank, valuation bound, stopping index, and solution. Run `python3 smooth-neighbors.py 2 3 5 11` or `python3 smooth-neighbors.py 2 3 5`. The Python program independently checks its list by direct factor removal through the largest answer. The full Pell proof and the bound excluding larger answers for every radicand are in [FIXED-GAP-PELL.md](../../../h4-output-degrees/split-specializations/binary-ground-16bit/FIXED-GAP-PELL.md).
