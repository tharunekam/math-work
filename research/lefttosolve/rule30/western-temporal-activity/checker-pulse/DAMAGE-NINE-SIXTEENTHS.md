# An additional one-sixteenth of cumulative checkerboard damage

In the one-site perturbation of the stationary Rule 30 checkerboard let A(N) count discrepancies in all rows through time N. Then
```
A(N) ≥ (9/16) N log₂ N − O(N).
```
This strengthens the coefficient 1/2 in AUTONOMOUS-CHECKER-PULSE.md. It concerns the localized defect on an alternating background. The single black seed on a white background has a different orbit.

Write d_r for the mean of D_r over its periodic spatial sequence, giving equal weight to both parities. Let r be the lag breaking the old joint period P, with P even. Thus D_r(j+P)=1−D_r(j). Put a=D_r(j), b=D_(r−1)(j+1), e=1 for odd j and 0 for even j. The next diagonal's increment q(j)=D_(r+1)(j) XOR D_(r+1)(j−1) is a(1−b) for e=1 and (1−a)b for e=0. Since b has period P and a flips under the P-shift, as ordinary integers
```
q(j) + q(j+P) = e XOR b.
```
Over 2P columns, mean(q) is therefore half the P-periodic mean of e XOR b. On a cyclic bit word with density d, at most the fraction 2d of consecutive pairs differ. Since at least P/2−P d_(r−1) of the P bits e differ from b, we obtain
```
d_(r+1) + d_(r−1)/4 ≥ 1/8.
```

If r−1 also broke the period, its anti-shift is P/2. Its weight over one P-block is P/2. The parity of the displayed sum of q over 2P is the parity of P/2+P/2, hence even. Integrating q over 2P leaves the new bit unchanged, so r+1 cannot break the period. In particular each maximal consecutive string of record lags has length at most two, except for the initial parity convention which has no asymptotic effect. Moreover whenever P/2 is even, shifting by P/2 flips b and keeps e, so the mean of e XOR b is precisely 1/2. The nonrecord immediately after a pair consequently has density at least 1/8.

For the accounting take finitely many consecutive complete record runs, all with P≥8. Let u be their number of two-record runs and s their number of singletons. Let H be the union of the neighboring nonrecord lags. Deduct 1/8 density from the hole immediately following every two-record run; these u holes are distinct and the remaining densities z_h are nonnegative. For any singleton r, its right hole has suffered no deduction. Its left hole has lost at most 1/8. The first inequality gives z_(r+1)+z_(r−1)/4≥3/32. Summing over the s singletons counts each fixed z_h with total coefficient at most 5/4. Hence
```
sum_(h in H) d_h ≥ u/8 + 3s/40 ≥ (2u+s)/16.
```
The 2u+s record diagonals themselves all have density 1/2.

Use all complete runs whose old periods lie between 8 and N/16, omitting an incomplete endpoint run if necessary. This leaves log₂ N−O(1) records. Every associated hole has lag at most r+1≤3P/4+1, and period at most 4P. Thus the number of discrepancies on each such diagonal before time N differs from N times its spatial density by O(P). Assign each hole to one adjacent record and sum the errors: there are at most two per record and the sum of the geometrically increasing P is O(N). Different lags count different spacetime cells. The four-step translation identifying the driven description with the autonomous single perturbation costs O(N). These facts give the bound above.

All-scale proof status: paper-level. A finite script checks the exact paired increments, period changes and density inequalities against the forward diagonals. The half-frequency at the center of the registered singleton remains open.
