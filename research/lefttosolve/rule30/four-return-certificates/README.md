# Four white sections in the Rule 30 diagonal dynamics

Start with the first track A white everywhere and the second track B black at its leftmost site. The rest of B is arbitrary. At lag 65,536, some A in the first 57 sites must be black at one of ticks 65,536, 131,072 or 196,608. A 56-site word attains the bound. A separate certificate proves sharp bounds uniformly over **every positive odd multiple** of 2^r for each r from 0 to 13. For example, all such multiples of 4,096 fail at 43 sites; a 42-site word passes at lag 831,488 = 203·4,096.

These are finite statements in the anchored two-track dynamics. They imply exclusion of the corresponding four equally spaced genuine singleton first-wrap agreements once all four sampled horizons include the tested sites. The registered Rule 30 center-frequency theorem requires an asymptotic signed-discrepancy bound, which remains open.

| Dyadic exponent r | Lag 2^r | First impossible width at that lag | First impossible width over all odd multiples | One odd multiplier attaining the preceding width |
|---:|---:|---:|---:|---:|
| 0 | 1 | 2 | 2 | 1 |
| 1 | 2 | 4 | 4 | 1 |
| 2 | 4 | 6 | 6 | 1 |
| 3 | 8 | 5 | 5 | 1 |
| 4 | 16 | 9 | 9 | 1 |
| 5 | 32 | 12 | 12 | 1 |
| 6 | 64 | 16 | 16 | 7 |
| 7 | 128 | 20 | 21 | 3 |
| 8 | 256 | 23 | 23 | 1 |
| 9 | 512 | 26 | 26 | 1 |
| 10 | 1024 | 30 | 32 | 9 |
| 11 | 2048 | 34 | 35 | 5 |
| 12 | 4096 | 37 | 43 | 203 |
| 13 | 8192 | 42 | 42 | 1 |
| 14 | 16384 | 46 | — | — |
| 15 | 32768 | 51 | — | — |
| 16 | 65536 | 57 | — | — |

Widths count sites starting with site zero. Each uniform row in the table rules out every odd multiplier at the stated width. Its example includes one multiplier and a starting word succeeding at the preceding width. For the pure power row at exponent 16, the extremal 56-bit initial word is `0xd5b3371a92c2c7`, with the low bit at the anchor.

## Why these searches are exhaustive

For j>0 the update is

```text
newA[j] = A[j] XOR (A[j−1] OR B[j−1])
newB[j] = B[j] XOR (newA[j] OR B[j−1])
```

The anchor has constant pair (0,1). From the temporal histories at j−1, cumulative XOR uniquely determines the temporal A word at j. Cumulative XOR then determines the B word up to its starting bit. The two choices produce complementary B words. A prefix can be discarded as soon as its new A bit is black at any of the three later ticks. An input farther east cannot change this result.

For a fixed lag the search counts every starting word. It runs twice, once with separate A and B temporal masks and once with both tracks interleaved in one mask. At lag 32,768 the two traversals agree at all 50 surviving widths, covering 2,330,991 nonempty prefixes. The largest layer has 213,734 words.

At lag 65,536 the periodic-prefix search counts 6,295,689 viable words. Its largest layer has 552,508 words at width 25. Four of the 56-site inputs pass every test, and none extends to 57 sites. While the known temporal period divides the lag, the search integrates one forcing period and uses its parity to select repetition or complementation. As soon as the computed period exceeds the lag, it retains only the trace up to the third observation. The interleaved traversal gives an independent replay of the full table. To run just the periodic-prefix implementation and the 196,608-tick spatial witness, use `node clocked-four-return.js 16`.

For arbitrary odd multipliers, a western time period p makes A at the next site periodic with period dividing 2p. The B forcing is then periodic with period dividing 2p, so the pair has period dividing 4p. All periods are powers of two. At a child with computed period P the observations at times j·2^r·u, j=1,2,3, depend only on u modulo max(2,P/2^r), rounded up to 2 whenever P<2^(r+1). Splitting every existing odd residue into all its lifts covers every positive odd integer. Periods may decrease in the minimal-period implementation; the retained congruence also includes the modulus of the parent.

Two implementations verify the uniform bound. The first integrates periodic forcing with its parity and explores each lifted residue separately. The second replays four copies of the western temporal word, computes the least common period by comparing halves, and keeps the set of surviving residues on each starting word. Their node counts describe different objects. Their first empty widths agree. Both certificates also replay their extremal witnesses directly in **space** for all 3d ticks.

## Reproduction

Run `node verify.js` in this directory for the two complete tables. The verifier checks every saved count, witness, and period against the calculations. For a short startup check, run `node verify.js 6`. The full calculation uses nonnegative arbitrary-precision bit arithmetic and needs no packages. The JSON tables retain the exact counts at each width. The all-unit table lists the maximum temporal period among live states in its minimal-period search.

The recurrence and its binding to the genuine singleton phases are in [DiagonalReturn.lean](../first-wrap/DiagonalReturn.lean). The generic kernel proof of temporal shooting is in [SectionShoot.lean](../first-wrap-section/SectionShoot.lean). The numerical widths in this directory were verified by exhaustive computation and direct witness simulations.

An unconditional lower width applies to every starting word and all positive multiples of a dyadic lag. The first 1+r−⌊B(r)/2⌋ sites of A repeat at lag 2^r, where B(r) counts an explicit sequence growing by iterated exponentiation. [Proof and finite checks](UNIVERSAL-WIDTH.md)

For a resumable rank-16 replay, `node verify-shard.js 16 5 i clocked` and `node verify-shard.js 16 5 i interleaved` check shard i, from 0 through 15. The exported reconstruction function checks that all shards are present and accounts for their common shallow nodes.

For three white sections, the exhaustive classification of all 1,024 lags has one exceptional periodic word. [Statement and finite decision bound](THREE-SECTIONS.md). Run `node verify-three.js` for both independent replays.

[Time reversal and a sharper all-rank lower width](TIME-REVERSAL.md) relates both tracks to the ordinary moving boundary. [Odd-step triples and six sharp all-multiplier bounds](ODD-STEP-DENSITY.md) gives the three-section density extremum, tested by `node odd-step-density.js`.
