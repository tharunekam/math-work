# How many regular marks fit at the H15 prime

At p=33,287 an integer interval of diameter 2,544,165 can contain at most 128 marks of a single unit-affine Ruzsa graph. This maximum is attained by a graph, with normalized base 2,121 and slope 16,032. The archived H15 coefficient 217102093/50331648 requires 257 marks by this diameter at level eight. Thus **every** witness meeting that coefficient over this prime needs at least 129 exceptions to a single regular component. With coefficient five, the sharp maximum regular occupancy through 2,949,120 is 146, so 111 exceptions are necessary. These bounds apply before the other prefix constraints are imposed.

| Level k | Marks required | H15 coefficient cap | Maximum regular occupancy | Necessary exceptions |
| --- | ---: | ---: | ---: | ---: |
| 0 | 2 | 4 | 3 | 0 |
| 1 | 3 | 34 | 3 | 0 |
| 2 | 5 | 207 | 4 | 1 |
| 3 | 9 | 1,104 | 5 | 4 |
| 4 | 17 | 5,521 | 7 | 10 |
| 5 | 33 | 26,501 | 11 | 22 |
| 6 | 65 | 123,674 | 21 | 44 |
| 7 | 129 | 565,370 | 46 | 83 |
| 8 | 257 | 2,544,165 | 128 | 129 |

The maxima in different rows may use different graphs. The actual H15 level-eight mark occurs earlier, at 2,410,920, whose interval can contain at most 124 regular marks. Thus a witness with 257 marks through that specific endpoint must have at least 133 exceptions at this prime. The stronger global result for the full archived integer list uses its actual marks at every location. [Full-packet optimum](PACKET-PRIMES.md)

Normalize the first mark in an interval to offset zero. Every regular offset j then satisfies Gʲ=1+s j modulo p for a primitive G and s≠0. Conversely the entire solution set in an interval starting at zero is representable by unit-affine parameters. The interval diameters here are smaller than p(p−1), so each modular label has at most one lift present. For 1≤j≤L with p∤j the slope is uniquely (Gʲ−1)/j. Multiples of p have no solution before the full period because G has order p−1. The verifier counts each nonzero slope and adds the initial anchor.

A primitive base and its inverse have the same maximum over slopes. Reflect any finite set of hits about its last offset M. A hit j becomes M−j for the inverse base and the new slope is −s/(1+sM). The denominator equals Gᴹ, hence is nonzero. Repeating the reflection proves equality of the maxima. This reduces the exhaustive scan to 7,040 inverse pairs of primitive bases. Each row includes an attaining base and slope. The verifier independently reconstructs its occupied offsets by the Chinese remainder theorem from the 33,286 exponent labels and compares that count with the interval scan.

Build and run `c++ -O3 -std=c++17 check_h15_windows.cpp -o check_h15_windows && ./check_h15_windows`. The source uses fixed-width bounded arithmetic and one slope counter per field residue. It also evaluates the 27 caps for the actual ranks, the exact archived coefficient and coefficient five through level eight. [Exhaustive verifier](check_h15_windows.cpp) · [Exact output](h15-window-maxima.csv)
