# Using two-site spatial differences improves the damage coefficient to 23/40

Continue the notation of DAMAGE-NINE-SIXTEENTHS.md. The mean Hamming density of D_i is d_i, the mean of its one-site spatial XOR difference is t_i, and r is the current doubling lag with previous period P. Write q_j for the increment at lag r+1. Its P-shift difference is u_j=e_j XOR D_(r−1)(j+1), where e_j is the parity of j. Hence the P-shift difference of q_j XOR q_(j+1) is u_j XOR u_(j+1). The latter has mean 1−t_(r−1), since parity changes at each site. On any shift-pair with this difference equal to 1, exactly one of the two values of q_j XOR q_(j+1) is 1. These latter values are two-site spatial differences of D_(r+1); their mean is at most 2 d_(r+1). We have proved
```
4 d_(r+1) + t_(r−1) ≥ 1.
```

For a singleton record this gives d_(r+1) + d_(r−1)/2 ≥ 1/4. For a pair ending with r, r−2 is a hole. Each increment of row r−1 is bounded by D_(r−2)(j) at an odd j, or D_(r−3)(j+1) at an even j. When r−3 is a record, its conditional density within each parity is 1/2, so the second contribution is 1/4. Otherwise r−3 is a hole and its unconditional density bounds that contribution. Suppressing finitely many startup records lets us assume the balancing shifts are even. In both cases,
```
d_(r+1) + (d_(r−2) + d*_(r−3))/4 ≥ 3/16,
```
where d* is zero on records and equals d elsewhere.

Sum this per two-record run and sum half the singleton inequality per one-record run. Every charged row is a hole. As a right neighbor its coefficient is at most one, and on the left its coefficient is at most one quarter: either it is immediately before a run, or it is two positions before a pair whose immediate predecessor is also a hole. Those roles are mutually exclusive, since the second role requires the next lag to be a hole. If there are u pairs and s singletons the sum of the charged-hole densities is consequently at least 3u/20+s/10 ≥ 3(2u+s)/40. Each of the 2u+s record rows contributes another 1/2. The same geometric O(N) endpoint budget applies to the two positions on the left as well. Thus the ordinary autonomous one-defect checkerboard orbit satisfies
```
A(N) ≥ (23/40) N log₂ N − O(N).
```
This is a written proof. The accompanying finite script checks the two-site inequality and the pair refinement against the explicit first 40 lag diagonals. The registered single-black-seed center-frequency question remains open.
