# Conditional delay after the first departure from the alternating tail

Let a normalized moving row have its right edge at coordinate 0 fixed black, with coordinate 1 toggling. The two exceptional infinite rows have arbitrary bit at coordinate 1 and alternating subsequent initial bits. Their temporal period is two. If an input is different from these two patterns, let k≥2 be the first position at which its initial bit equals the preceding bit. Coordinates k−1 and k are identical alternating temporal columns; this follows by starting at the pinned edge and following the alternating prefix.

For p=2,4,8,16,32,64 the minimum and maximum possible first lag-p discrepancy, minus k, are respectively

| p | Minimum offset | Maximum offset | All reachable raw states | Rotation classes |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 6 | 3 |
| 4 | 2 | 2 | 10 | 4 |
| 8 | 4 | 4 | 34 | 7 |
| 16 | 5 | 5 | 66 | 9 |
| 32 | 7 | 15 | 2,114 | 73 |
| 64 | 10 | 104 | 171,778 | 2,724 |

The two stated alternating tails are exactly the normalized infinite inputs fixed at lag 64, hence also at lag 2,4,8,16,32. This is a classification over all spatial depths, including infinite inputs. The seed of the stationary density problem is one instance, with k=2. These period tests give no result at higher exponents or on stationary frequency.

## Why finite enumeration suffices

Hold a lag p fixed. A pair (a,b) consists of two length-p cyclic temporal words at successive sites. The next site's temporal word c must satisfy c[i+1]=c[i] XOR (a[i] OR b[i]). If the forcing word has odd weight, the current first-half word cannot be extended by any p-periodic c: at the next site the first lag discrepancy occurs for either possible initial bit. If its weight is even, there are exactly two temporal words c, which are complements. Each extends the current pair to (b,c), and either choice is realized by the corresponding initial bit. This criterion is the elementary parity of triangular T-function lifting, also formalized in the Wolfram Institute's TFunctionCycles. Equal prefixes at times 0 and p imply equality throughout the temporal cycle on every earlier site by the triangular Rule 30 update.

Start with the all-black temporal word at coordinate zero and either alternating phase at coordinate one. Explore every reachable ordered word pair. Remove all vertices without successors, and repeat, allowing a vertex to remain as soon as it has at least one surviving successor. At the fixed point just four actual ordered pairs remain for each listed p: the two initial pairs, each with its one viable continuation, and the two opposite alternating pairs, each with its one viable transition to the other. Thus the two infinite traces have no intervening transient choices. For every other input, the first departure at k produces a pair of equal alternating words. Off the live set, the exact minimum and maximum future waiting times are computed on the remaining acyclic graph, assigning an odd-forcing vertex distance one to the next discrepancy. The bounds in the table are both attained, by independently replayed finite inputs included in the raw results.

The raw implementation performs time-ordered Boolean updates to compute each child and backward leaf elimination. The independent quotient implementation rotates the entire pair by a common time shift, uses a parallel prefix-XOR for the successors, and finds cyclic components by a two-pass depth-first search. Each surviving quotient class comparison counts both labeled choices when they coincide. The partial exploratory run for p=128 is excluded.

For example the finite word 0x610e427263635e4c630b002121, interpreted least-significant bit first with an identically zero tail, first deviates from the alternating spatial tail at k=2 and first differs under 64 ticks at column 106. The minimum, column 12, is attained by another finite word with the same k. For p through 16, the first discrepancy is independent of every bit after k. The compact Lean candidate FirstDefect.lean encodes precisely these four first differences and the embedding into the moving Rule 30 recurrence. Full-graph results are checked numerically here; no kernel acceptance is claimed by this record.

- https://github.com/WolframInstitute/Rule30PrizeKit/tree/main/equivalents
- https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf
