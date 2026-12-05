# Independent review of the prescribed-ends construction

The two assertions in `../prescribed-digits/RESULT.md` and `MULTIPLICITY.md` follow from the stated hypotheses. Write (T(n)=n(n+1)/2).

* For a suffix with (i) fixed decimal digits, adding (2t·10^i) to the index changes its triangular value by (t·10^i(2n+1)+2t²·10^{2i}). Every index stays congruent to zero modulo 20, so the coefficient of the next digit is one modulo 10. The resulting class modulo (2·10^{l+1}) imposes the entire physical suffix, including its units digit.
* For a physical prefix beginning with 5, the real interval of admissible triangular values lies below (6·10^N) and has length (10^{N-h}). The inverse triangular derivative is at least ((2/7)·10^{-N/2}). The interval of admissible indices therefore has length at least ((2/7)·10^{N/2-h} ≥ (200/7)·10^l > 2·10^{l+1}). It contains an index from the required residue class, including the half-open endpoint convention.
* The walks on the five allowed digits account for physically distinct prefixes and suffixes. On the even-step sublattice the vector (1,2,1) has eigenvalue 3. Odd steps produce (2·3^r) walks, and positive even lengths (2r) produce (4·3^{r−1}). Different physical word pairs constrain disjoint sets of inputs, justifying multiplication of the prefix and suffix lower bounds.
* The target with k twos followed by k ones is exactly (T(2(10^k−1)/3)). The target is fixed for each k, shared by every corresponding constructed input. The result leaves the middle digits free.

As a direct check independent of the construction algorithm, enumerating all integers (1≤n<50000) with triangular values in [500000000,600000000) realizes all 30 combinations of leading difference 1 through 5 and trailing difference 0 through 5 for (N=8,h=l=1). An independent path enumeration also reproduced 6, 48, and 108 distinct physical word pairs at the three published test sizes, and 972 at (k=16,h=l=7).
