# Independent arbitrary-integer replay

Both anchor parities at every exact frontier were checked. The four- and five-translate runs used the binary-search procedure in the source at b96f1b99c900a5f32aa2b65718fccf118b799862. For six translates the bounded-cache implementation at d90812a5fa6d10ecb968a95a6b311b97f5c43818 tested all four boundary cases directly. Prime witnesses in these receipts are recorded only when the selected mask representatives realize them. The complete positive prime constructions for all three budgets are in fixed-prime-witnesses.json.

| Number | Even anchor, last success / first failure | Odd anchor, last success / first failure |
|---:|---:|---:|
| 4 | 55 / 56 | 54 / 55 |
| 5 | 86 / 87 | 85 / 86 |
| 6 | 106 / 107 | 105 / 106 |

The six-translate negative cases required 564,230 and 611,742 search calls respectively under the second implementation. Source SHA-256 becce190b7467ae3ada20b0deea0f75d3fd5f5a932918fa1fa4ee25c68063e38. Local command `python finite_prime_packing_compact.py 6 106`. Exit 0, elapsed 881.729986 seconds, maximum resident set 17,296 KiB. The other exact commands were `python finite_prime_packing.py 4` and `python finite_prime_packing.py 5`. These are integer search checks.
