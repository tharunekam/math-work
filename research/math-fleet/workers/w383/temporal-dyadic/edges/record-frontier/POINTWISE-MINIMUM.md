# The minimum over all normalized initial rows

For every r from 0 through 15 inclusive, the minimum first discrepancy at lag 2^r over all normalized initial rows is

```text
1, 3, 4, 6, 7, 9, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29.
```

Rowland lists the first eleven entries in “Local Nested Structure in Rule 30”, §3. These calculations agree with all of them. Each minimum can be attained by a finite initial row, but the witnesses may vary with r. In particular the finite initial row represented by the right-moving bit word 199 attains both 27 and 29 at r = 14 and 15. No asymptotic upper bound is inferred.

Fix the rightmost edge bit at one. On j more free positions write the full word as w=2x+1. The tick is w XOR ((w << 1) OR (w << 2)), modulo 2^(j+1). Each output bit is its own input bit XOR a function of the preceding two inputs. Thus this is a permutation, it commutes with truncation, and extending any cycle by one coordinate either gives two cycles of its former length or one of twice that length. Arbitrary initial prefixes can be extended by zeros without changing their entire future on that prefix.

The first index attaining a cycle longer than 2^r is the required minimum. Every lower width returns after 2^r ticks for every initial configuration; at the first larger width, a longest cycle supplies a row which differs at precisely that newly added coordinate.

Two independent procedures are included. The first visits every state and every cycle separately at each width up to 26. The second starts from the one edge state and lifts every cycle through width 29. Their complete cycle histograms agree through 26. An independent high-period check starts from the 302 maximal width-26 cycles and verifies that 66 double at width 27; none of those 66 double at width 28. A single length-65,536 orbit at width 29, together with the one-bit lift upper bound, certifies its maximum. All first-record entries through 29 are therefore corroborated by both methods. This is executable finite evidence. The infinite-threshold deductions have separate mathematical and Lean receipts where indicated in STATE.json.
