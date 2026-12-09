# The exact Fibonacci offset budget through one hundred million

For an integer n, minimize w=F_s+F_t² over its original admissible representations n=p+w, with p an odd prime, s,t≥2 and at least one Fibonacci value odd. The greatest such minimum on **5≤n≤100,000,000** is **976,753**. The sole attaining integer is 94,478,604. It has the witness

    94,478,604 = 93,501,851 + 2,584 + 987²,    (s,t)=(18,16).

The first 40,000,000 inputs had uniform budget 196,443. Exactly five of the next 60,000,000 inputs require more. The complete list below records each minimum, its indices and the associated prime.

| Input | Least offset | s | t | Odd prime |
| ---: | ---: | ---: | ---: | ---: |
| 51286929 | 317812 | 28 | 2 | 50969117 |
| 64809317 | 317980 | 28 | 7 | 64491337 |
| 74299169 | 317980 | 28 | 7 | 73981189 |
| 86324222 | 204339 | 27 | 11 | 86119883 |
| 94478604 | 976753 | 18 | 16 | 93501851 |

The prefix record increases for the first time at 51,286,929, next at 64,809,317, and finally at 94,478,604. The 74,299,169 witness ties the preceding prefix record. All five exceptional bins occur exactly once on their respective ten-million-input blocks.

Two different exhaustive computations covered every input in [40,000,001,100,000,000]. The first scans all ordered offsets in increasing order for each input and tests the odd residual in a byte sieve. The second translates a packed prime bit vector, intersects it with uncovered integers, and counts the newly covered bits and their least input, offset by offset. They agree on every histogram bin and the first input in each bin for each of the six blocks. The computational cap was 1,000,000; all inputs were reached, so larger offsets cannot affect any of these minima. The [previous interval](../forty-million/README.md) and its kernel-verified 30,000,000 baseline supply the rest of the prefix. The hundred-million conclusion here is computational; kernel receipts will be recorded separately. The unrestricted conjecture remains open.

Reproduction:

    node measure.cjs > result.json
    node replay-bits.cjs result.json > replay.json

Compare both outputs to the enclosed JSON files. The two programs use different sieve representations and different input enumeration orders.
