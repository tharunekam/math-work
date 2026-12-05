# A sharp finite trigger for the variable-gap 101011 exclusion

Let $C=101011$ and call $C0^q$ a complete legal block for $q\ge7$. Suppose a binary column has period $p>0$ at all times from $N$ onwards. Start at time $T\ge N$. If a factor starting there consists of consecutive complete legal blocks and has **total length at least $p$**, then the entire tail from $T$ is a periodic concatenation of legal blocks.

The proof identifies cuts without guessing their residues. If the factor length is exactly $p$, its final boundary closes the period. If its length is larger, the bit at $T+p$ lies strictly inside the factor and equals the first bit of $C$. Indeed period $p$ copies the whole six-bit prefix $C$ to that position. Inside any complete legal block a black bit can occur only at offsets $0,2,4,5$ of its core. The three interior offsets start, respectively, with 1011, 11 and 100. None is the prefix of $C$ of that length. These witnesses end inside the same complete block because of the seven following zeros. Therefore $T+p$ is another core start. The segment $[T,T+p)$ is precisely a nonempty concatenation of whole legal blocks. Its repetition gives the desired periodic sequence of gap lengths and the full column tail.

Applied to the singleton exclusion stated in W51’s variable-gap source for periodic repetitions of $C0^{q_1},\ldots,C0^{q_m}$ with every $q_i\ge7$, this implies that an eventually $p$-periodic singleton column cannot contain such a legal factor of length $p$ or more after its onset. Since each block lasts at least 13 ticks, **$\lceil p/13\rceil$ complete consecutive blocks suffice**. The argument with two coincident cut residues among $p+1$ cuts is valid and gives the weaker bound of $p$ blocks.

Both bounds are sharp for the language implication. For $p\ge14$ put $h=\lceil p/13\rceil-1\ge1$ and $e=p-1-13h\ge0$. Form the cyclic word
$$
(C0^{7+e})(C0^7)^{h-1}1.
$$
It has length $p$ and contains $h$ complete legal blocks occupying its first $p-1$ ticks. At the seam its final 1 followed by the first three bits of $C$ creates 1101. This factor is impossible in an infinite legal concatenation: its only adjacent ones are the last two bits of a core and the next seven ticks are white. The seam is the unique occurrence of 1101 per period, so the example also has least period $p$. These are abstract periodic binary words witnessing optimality of the combinatorial inference; their realization as singleton columns is not assumed. For $1\le p\le13$ one complete block already meets the threshold.

The factor begins at an age $T\ge N$, where the proposed center period is already in effect. [Variable-gap exclusion](../lean/Rule30GapInstances.lean) · [One-period cutoff](../lean/Rule30GapCutoff.lean)

## For a fragment with neither cut specified

For a nonzero periodic binary word, membership in the cyclic legal language is determined by its factors of length eight. To see this, use the following three local rules, all valid in a legal concatenation.

1. Every adjacent pair 11 has 1010 immediately before it and 00 immediately after it. The left and right checks have lengths six and four.
2. For $2\le q\le6$ the factor $10^q1$ is absent. The longest such test has length eight.
3. Every black bit at $i$ has a terminal pair 11 starting at one of $i-1,i,i+2,i+4$. This entire test uses seven ticks, from $i-1$ through $i+5$.

For a full parsing proof lift the cyclic sequence to all integer positions. Let a marker be the first tick of an adjacent pair 11. By rule 3, a nonzero periodic sequence has at least one marker per period, and every black bit belongs to the core forced by some marker. Rule 1 puts that core exactly four ticks before the marker. After its terminal pair are at least two white ticks. There is a next black bit by periodicity, and rule 2 makes the intervening gap at least seven. Any later marker must start at or after this next black bit, so its core begins at least five ticks after the previous marker. In particular distinct forced cores are disjoint. The first black bit following the gap belongs to one of those cores and has to be its first bit, since an earlier start would fall in the white gap. Iterating gives all core starts and all intervening gaps. Every legal parsing must use each adjacent pair as the terminal pair of a core, and each core has exactly one such pair. Hence this parsing is unique up to the arbitrary choice of its first cyclic block. Shifting by the clock period preserves all markers and the sequence of gaps repeats after the number of markers per period.

The all-white periodic word is the sole extra cycle. Every eight-tick window in it is legal because white gaps can be arbitrarily long, but it has no marker and has no decomposition into nonempty black-containing cores. Thus local admissibility permits precisely this cycle and the legal nonempty cyclic concatenations.

An arbitrary legal fragment of length $p+7$ tests all $p$ starting phases of eight-tick windows. Hence it suffices to force the entire nonzero periodic tail into the language, even when the fragment starts and ends inside white gaps. The constant seven is sharp. The illegal cyclic word $(C0^6)^\infty$ of least period 12 contains $0^6C0^6$, an extendible legal factor of length $18=12+6$. More generally a cycle with one gap of length six and all other gaps legal contains an extendible factor of length $p+6$, starting at the first zero of the short gap and ending at the last zero of its next appearance. There is exactly one short gap per period, so the exhibited periods can be arbitrarily large and primitive.


## Independent finite graph verification

Run `python check_pumping_language.py`. The generator has 13 states, one for each next position of the minimum block. At its seventh white tick it can begin the next core or emit more white ticks. The verifier enumerates all 128 seven-bit contexts and all 256 eight-bit windows from every generator state. Exactly 13 contexts and 14 windows occur. The 13 contexts around the minimum periodic word are all different. Its 13 overlapping eight-bit windows give a directed 13-cycle through them; the only additional edge is the all-white self-loop. Every nonwhite closed walk therefore traverses the entire 13-cycle between any two stretches of additional whites. This independently certifies the parsing statement for cycles of every length.

The verifier also forms a product of the local window graph with subsets of generator states. Starting at all legal seven-bit contexts, it verifies closure and nonempty generator state after every locally allowed edge. All 13 reachable product states and 14 transitions pass. Finally the illegal period-12 example passes every seven-bit window, and its sole illegal eight-bit starting phase reads `10000001`. Eight is the least window length that distinguishes the full cyclic language.
