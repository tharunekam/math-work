# Exact adjustable logarithmic growth for permanent matching rows

Fix a density-one host of positive integers, a finite B₃ seed inside it, and an exponent 0≤α≤1/7. There is a globally maximal B₃ row in that host extending the seed, carrying the permanent matching conclusions of *UniversalPermanentMatchingRow.md* for every target on its prescribed unbounded subsequences, and satisfying
```
liminf_{X→∞} log |A∩[0,X]| / log X = α.
```
In particular the 1/7 lower estimate from the growing-front construction can be attained exactly while preserving all the other conclusions. The value α is a choice for these constructions, not an upper bound over all B₃ rows.

Use the previous growing-front proof for the ordinary auxiliary and target steps. In addition, schedule infinitely many auxiliary jumps of a fixed type on which the first potential site is delayed. These jumps add no permanent protection lists. At the old endpoint T the population is between T^(1/3−o(1)) and O(T^(1/3)); the upper bound follows from distinct triple sums. For fixed α>0 put S=ceil(T^(1/(3α))) and choose a prime
```
p ≍ max(T,S^(1/3)),
```
with the fixed lower constants in the leading-bin construction. Thus S=O(p³). After selecting a leading-bin cutoff j₀ use translation −j₀B²+w with w chosen in [S+B²,S+2B²] instead of [B²,2B²]. The separation marker and the restrictions modulo P are unchanged because the range length stays B². The old maximum is still sufficiently small compared with p even when the new prime grows faster than T. At the end of this jump the endpoint is comparable with p³ and the retained population is ≫p at this fixed auxiliary type. For the lower endpoint size use the elementary B₃ counting bound on the entire row.

Here the delay exceeds the window width: S≥T^(7/3) when p is comparable with T, and S is comparable to p³ when the larger S^(1/3) determines p. Host losses among the first Y positions of the cut front have expectation bounded by a constant times
```
(P/B²) · |[0,S+Y+2B²]∖H|.
```
For Y≥S this is o(Y/B²) by exactly the slow product and density-one estimate from the growing-front proof. For the whole tail one also uses S=O(p³), so the total expected host loss is o(p). Tail protection losses are unchanged because every tested translation interval still has length B². Apply the previous finite logarithmic mesh selection only at Y≥S and at the whole tail. For X≤C S with fixed C, the old population already gives X^(α−o(1)). For X> C S the retained front supplies ≫min(p,X/p^(2+o(1))) until the new endpoint: if p is comparable to T the crossover with the old population was at most T^(7/3+o(1)), and α≤1/7. If p is comparable to S^(1/3) the entire jump ends at O(S), so the old population suffices at all intermediate scales. Intermediate cases where the two prime bounds are comparable satisfy either estimate.

No new vertices occur below S. Immediately before the chosen delay the old population is at most O(T^(1/3)), and log S=(1/(3α)+o(1))log T. Hence along these infinitely many cuts the lower exponent is at most α. All ordinary and target jumps retain their former lower exponent 1/7 and each delayed jump has the preceding lower exponent α. This proves equality. For α=0 choose the delayed jumps with log S/log T tending to infinity, taking p comparable to S^(1/3). The old-population upper estimate gives a subsequence of exponents tending to zero, while nonnegative logarithmic growth gives the lower bound.

Putting the new auxiliary delays between completed gadget or target stages preserves every previously reserved congruence fibre. Later ordinary target jumps are still prepared for all finite threshold constants and unbounded fixed-type occurrences retain their positive critical endpoint densities.
