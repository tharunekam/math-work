# Independent replay through input index 36 billion

The first program in this directory reproduced all 123 rows through index 4,000,000,000, including zero. The separate 128-bit extension swept indices 4,000,000,001 through 36,000,000,000 inclusive in sixteen contiguous half-open intervals of two billion indices. All sixteen runs exited successfully. Their twelve output index pairs, concatenated in increasing order, exactly matched the four wide reference shards. The wide replay took 252.08 seconds on this machine.

Compile `enumerate36b.cc` with `g++ -std=c++17 -O3`. Running the executable with `4000000001 36000000001` covers the complete wide interval and prints the incoming and outgoing triangular indices. The period-200,000 low-digit residue test and modulo-30,030 square test are necessary conditions. Candidate acceptance uses exact integer squares and 128-bit intermediate values. An independent Python verification, using arbitrary-precision numbers and decimal strings, tested every emitted pair.

The combined 135 witnesses give 3,987 pairs of possible starting indices for the current two-word reduction. None matches the third prescribed output. Exactly one pair admits the required anchored insertions, the same 21 and 2211 pair already identified in the 4-billion census. The JSON receipt also lists all positive-slope rational lines with three or more observations.

## Prior records for the wide values

W07's separate `seeds.txt` had already recorded the following three inputs in this wider interval. Its `extra-seeds.txt` recorded terms 101–120 before the present run, and @yantisj2's earlier public note had already given Lean proofs for 101–116. The December 3 archival comparison included both W07 tables. No worldwide priority is inferred for any other value.

| Term | Input index n | Triangular input T(n) |
|---|---:|---:|
| 124 | 4447188406 | 9888742361454004621 |
| 125 | 4714797473 | 11114657608060991601 |
| 131 | 10629020136 | 56488034531061239316 |

W07's table also contains the valid input of index 43,086,780,966, outside this census. Its value is 928235347027573337061, with D = 76612213725224004765 = T(12378385494).

- [W07's earlier ordinary seeds](https://github.com/tharunekam/math-work/blob/783255999afc09868a0e687579502875fe27ae01/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/scout/seeds.txt)
- [Prior membership records and independent first census](CENSUS.md)
- [Proof and certificate for the four index lines](INDEX_LINES.md)
