# Many finite initial rows realize Rowland's persistent single-bit choice

Use a width-53,208 register with its low bit black and white left tail. In addition to the explicit pair, at least **2^4847−2^4831** distinct such preceding registers keep their highest column white for their entire future. Each permits toggling the next initial bit to exchange the eventual black frequencies 1/4 and 3/4 in column 53,209.

Fixed-output reconstruction determines x_(j−2) from y_j, x_(j−1), x_j by x_(j−2)=y_j XOR (x_(j−1) OR x_j). Suppose an output row agrees in its first R cells with a phase of the known period-16 template. Choose its predecessor's highest bit white, and its second-highest bit arbitrarily. Reconstruct right to left. At the right end of the known segment, allow all four possible boundary pairs. For each successive template bit, map all remaining pairs through the displayed equation. When the resulting set has just one member, both reconstructed bits there coincide with the stationary predecessor, which is one candidate. Determinism from that pair then forces agreement farther left, including the two white boundary tests and the black first cell. If ℓ output bits were needed for this synchronization, a safe known width for the predecessor is R−ℓ. This reasoning works for *every* possible value in the previously unknown suffix and both choices of the second-highest predecessor bit.

Starting with the entire stationary width-53,208 register at time phase 3, the certified process allows 4,846 consecutive backward steps. Every step has two independent choices, always maintaining a white highest bit. For any d≤4846 the resulting 2^d initial rows are distinct. If two rows had agreed initially, deterministic forward evolution would recover the same value of the chosen second-highest bit on every prespecified intermediate row. Upon reaching the template after d steps, the driver remains white forever. Rows constructed for pairwise incongruent durations d modulo 16 also differ, since their eventual full-prefix phases differ and the template has least joint period 16. Summing over d from 4,831 to 4,846 gives the stated bound.

There are 2^53207 possible preceding registers with fixed black first cell. The probability of permanent direct influence in the fair-prefix model therefore obeys

```
(1−2^(−16))·2^(−48360) ≤ Pr(permanent direct effect at 53209) ≤ 2^(−26604).
```

The upper estimate follows from the kernel-accepted finite trace-pivot bijection in sensitivity/. The lower estimate uses the exact four-state finite synchronization calculation in `inverse-coupling.cjs`, with all sixteen phase depths in `inverse-coupling.json`. The finite table and its counting argument concern the left moving diagonal, not the singleton center. Right-to-left preimage reconstruction uses standard left permutivity of Rule 30; the Wolfram PrizeKit Preimages module also exploits synchronization of inverse boundary choices by a spatial 010 marker.
