# Two finite Rule 30 seeds realize the two left-edge choices at column 53,209

Eric Rowland identified the first candidate column and its two possible successor words in *Local Nested Structure in Rule 30*, Complex Systems 16 (2006), pp. 257–258, §5. His paper leaves open there whether both words arise from rightful initial rows. The following construction supplies two finite witnesses. It also gives different fundamental period *lengths* at a later column.

| Moving column | Initial row A | Initial row B |
| --- | --- | --- |
| 53,207 | 0000110001010011 | 0000110001010011 |
| 53,208 | 0000000000000000 | 0000000000000000 |
| 53,209, from time 0 | 0000010000110001 | 1111101111001110 |
| 53,562, from each first joint return | 1000101001010111 | 0000110100001101 |
| First 16-step return starts for the whole 53,562-column prefix | 551 | 481 |

Use bit 0 for column 1, the first black cell of the initial row. Columns at both ends outside the supplied seed are initially white. The coordinates are physical site j−t at time t, where j is the zero-based bit index. The two seeds are the hexadecimal natural number in `seed.hex` and its XOR with 2^53208. Thus they are finite nonzero rightful rows differing in one cell. Left of bit 0 all moving rows remain white.

Write a_t,b_t for the preceding two columns. The next column satisfies c_(t+1) = a_t XOR (b_t OR c_t). On a p-periodic pair (a,b), traverse one period from both initial bits and examine the two resulting end bits. A constant return map has one fixed choice. The identity has two fixed choices. A flip has a closed orbit of length 2p, whose two starting bits are exchanged by shifting time by p. Starting at white left boundary and fixed black first column, construct the chosen closed prefix one column at a time. At 53,209 the preceding column is white at all times, so the two choices are complementary forever. Their weights over the 16-cycle are four and twelve. Time shifts preserve these weights.

The packed prefix map at width w is ((x << 2) XOR ((x << 1) OR x)) modulo 2^w. All inputs to a moving bit are at that site or to its left. Truncating at width w therefore preserves the first w bits of the unbounded physical orbit at every time. The equalities displayed in `replay.json` compare *whole prefixes* 16 time steps apart. Determinism extends each equality through all future times. A period of the infinite repeating top-bit trace must stabilize its length-16 cyclic word under rotation. Exhausting its 16 rotations gives least periods 16 and 8 at column 53,562. For the singleton seed the same width has its first whole-prefix 16-step return from time 71,609, with period 16 at 53,562 and density 1/4 at 53,209.

Run `node realize.cjs` in this directory to reconstruct the specific seed from the transfer recurrence and replay the results. Run `python3 verify.py` for a separate numerical verification from the literal seed, using the four nonzero truth-table cases of rule 30. Only the JavaScript construction and replay had executed when this note was staged. These calculations concern the left edge. The registered problem asks about the fixed spatial origin under the singleton seed, which in moving coordinates samples column t+1.

[Rowland's paper](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf)
