# Temporal flips and spatial period-two defects

For any fixed site z in any Rule 30 orbit, let E count instants with x(t,z−2)≠x(t,z), let T count flips of x(t,z) over the same time steps, and let U count flips one site to the west. On every finite interval,
```
2E ≤ 3T+4,     T ≤ 2E+3,     U ≤ 2T+2.
```
All three leading constants are sharp on actual periodic Rule 30 configurations. On the 7-cell ring the rows 1,67,100,63 (least significant bit at site zero) form a period-four orbit. The period totals (E,T,U) at sites 0,1,2 are respectively (3,2,2),(2,4,2),(3,2,4). Repetition gives the same ratios on the infinite lattice and arbitrarily long intervals.

To verify the inequalities, put u=x(t,z−1), b=x(t,z), e=x(t,z+1), and encode the three bits by u+2b+4e. In that order use the potentials
```
H_ET = [0,2,1,3,4,2,1,3]
H_TE = [2,0,3,1,2,0,3,1]
H_UT = [0,1,0,1,2,1,0,1].
```
For one local transition from s to s′ one has 2E+H_ET(s)≤3T+H_ET(s′), T+H_TE(s)≤2E+H_TE(s′), and U+H_UT(s)≤2T+H_UT(s′). All 32 choices of five consecutive input bits verify these statements. Summing preserves the exact potential change and gives the displayed endpoint errors. In particular T/N tends to zero exactly when E/N tends to zero, and vanishing flips propagate one site farther west, hence to every fixed site west of z.

Two additional potentials give E≤3B+3 and E≤3W+2, where B and W count the two center colors. Write bits as integers, and take
```
H_B(u,b,e)=b+e+(u XOR b XOR e),
H_W(u,b)=u+1−b.
```
Then E+H_B(s)≤3b+H_B(s′), and E+H_W(s)≤3(1−b)+H_W(s′). At a singleton origin, H_B initially equals 2, so the first bound has endpoint cost at most 1. The white bound's endpoint cost 2 is actually needed at prefix length two. The seven-cell orbit above at site zero gives exactly three defects per white. On a 15-cell ring, rows 381,17157,25996,15575,1873,18779,32584 form a period-seven orbit. At site five there are three defects per one black.

Thus a positive lower temporal density of this single two-step spatial mismatch would force positive lower temporal densities of *both* center colors. Neither the positive defect density nor the stronger registered singleton frequency one half follows from the inequalities. On the actual first 524,288 rows, independent evolution counted 262,633 defects, 262,513 black samples, and 261,775 white samples. The attached finite checker tests every prefix against the two color bounds. These concrete counts are a finite observation, separate from the uniform inequalities. The three flip inequalities and the 7-ring sharpness witness received independent 32-case and ring replay.

The Lean sources are submitted to a strict pinned checker. A Lean verdict will be recorded separately upon completion. The spatial and time representations in these statements both use the integer-lattice rule l XOR (b OR r).
