# Short temporal returns near every old occupied site

In any full-line Rule 30 orbit, fix a spacetime square with spatial width and temporal length L=2R+1, where R=3^k−1. Its central cell is black and its time is at least R. Let M count all black observations in that square. Let E_g count black observations there whose immediately preceding black observation at the same spatial site also lies in the square, at most g ticks earlier. Then
```
M ≥ 4^k,        M ≤ 3E_8 + 7L,        M ≤ 4E_7 + 7L.
```
The first bound is the earlier short-range black packing argument, now checked by the Lean kernel. For the other two, sum the independently checked temporal inequalities 2B≤A+3E_8+5 and 2B≤A+4E_7+5 over columns in this square. The A-count is that of the same rectangle translated two sites to the east. At most 2L additional black observations can enter through those columns. Rearranging gives the two estimates. The certified statement rectangle also allows arbitrary width W and time length n, replacing 7L by 5W+2n. The exact clock semantics show that each eligible black return is counted once.

In particular the fraction of black observations followed backwards in the window by another black within eight ticks is at least (1−7(2·3^k−1)/4^k)/3. With seven ticks, the denominator is four. These lower bounds tend uniformly to 1/3 and 1/4 as the square grows around any sufficiently old occupied site. They include squares centered on a black observation of the registered single-seed orbit. The sites contributing close returns can vary across the square.

For that actual seed, all black observations through time 2R lie in columns −2R,…,2R. The cumulative count M on this whole triangle is at least 4^k. Summing across the enclosing rectangle of width 4R+1 and height 2R+1 proves, without a data-dependent premise,
```
4^k ≤ 3E_8 + 24R + 7,      4^k ≤ 4E_7 + 24R + 7.
```
The same limiting lower fractions hold over all prefix heights N: choose the largest k with 2·3^k−1≤N. Monotonicity gives M(N)≥4^k, while the rectangle [-N+1,N−1]×[0,N−1] costs at most 12N in the finite inequality. Since N<2·3^(k+1), the relative error is O((3/4)^k). This is a spacetime population result. It does not establish the distribution of return gaps in any one preassigned column or the center half-frequency.

The theorem EveryPrefixReturns.every_prefix also verifies the all-prefix limiting statement directly in natural-number arithmetic. For every integer q and each n≥2·3^(216q), the full rectangle containing the n-row singleton prefix obeys qM≤3qE_8+M and qM≤4qE_7+M. The proof selects the enclosing triadic scales and verifies the estimate (k+3)3^k≤3·4^k by induction.

Native Lean 4.33.1 verifies every finite inequality displayed above. The proof connects an explicit injection of 4^k sites into the exact list of black observations to the temporal clock estimates. The integer inequalities imply the two lower limits by letting q grow. The rectangle contains both endpoint rows and the rule uses an infinite, white exterior for the single-seed initialization.
