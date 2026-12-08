# A complete 100-column singleton return

The physical 100-bit prefix returns to its singleton state after 2^41 steps. Among the 56 candidate half-sizes lifted from the 92-cell phase screen, exactly seven pass every one of the first 50 delayed odd-column gates. Their residues modulo 2^41 are

```
0, 4, 202926718980, 652835028996, 1219770712068, 1906965479424, 1924145348608.
```

The 96-cell test had retained fifteen residues. The 100-cell test evaluates all 32 genuine physical phases of the 2^36-step block. Each phase runs through sixteen 2^32-step transfer segments. At each of the resulting 512 joins the scalar decoder checks the entire 100-bit state. It expands the upper triangular truth table one bit at a time, performs the remaining unaligned physical ticks directly and reads the first failed gate from the resulting scalar orbit. A separate packed composition gives the identical 56 first failures and full sequence of block states. Both methods close at the initial singleton state.

Every genuine positive agreement has an even circumference. The seven independently recorded odd periods after this screen halve its phase allowance seven further times, as in [the 96-cell deduction](../RANK-41.md). Its upper Banach density is therefore at most 7/2^49. Consequently the first-wrap exceptional count obeys the proposed eventual integer inequality for each individual multiplier from 1 through 80,421,421,917,330. This leaves the quantification over arbitrarily large multipliers and the separate signed ring discrepancy open.

The independently evolved 160-bit state at the specific half-size 202,926,718,980 fails observation 51. It excludes that individual circumference. It supplies no exclusion of all translates of the residue modulo 2^41. The next screened positive candidate above half-size 4 is thus 652,835,028,996, and circumference 8 is the sole positive agreement through 1,305,670,057,991.

Run `node verify-full.js` in this directory for both complete reconstructions and the source-bound 16-shard audit. Run `node verify-full.js segment i` for any integer i from 0 through 15 to recompute its remaining 24 transfer lanes over the corresponding 2^32 physical ticks. The original eight lanes have the separate `node verify.js segment i` replay. The ordinary verifier reads all saved transfer results and checks the exact row and source identities. The additional argument recomputes the tick tables in the chosen interval.
