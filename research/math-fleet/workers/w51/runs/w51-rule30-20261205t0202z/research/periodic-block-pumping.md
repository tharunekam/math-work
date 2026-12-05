# A sharp finite trigger for the variable-gap 101011 exclusion

Let $C=101011$ and call $C0^q$ a complete legal block for $q\ge7$. Suppose a binary column has period $p>0$ at all times from $N$ onwards. Start at time $T\ge N$. If a factor starting there consists of consecutive complete legal blocks and has **total length at least $p$**, then the entire tail from $T$ is a periodic concatenation of legal blocks.

The proof identifies cuts without guessing their residues. If the factor length is exactly $p$, its final boundary closes the period. If its length is larger, the bit at $T+p$ lies strictly inside the factor and equals the first bit of $C$. Indeed period $p$ copies the whole six-bit prefix $C$ to that position. Inside any complete legal block a black bit can occur only at offsets $0,2,4,5$ of its core. The three interior offsets start, respectively, with 1011, 11 and 100. None is the prefix of $C$ of that length. These witnesses end inside the same complete block because of the seven following zeros. Therefore $T+p$ is another core start. The segment $[T,T+p)$ is precisely a nonempty concatenation of whole legal blocks. Its repetition gives the desired periodic sequence of gap lengths and the full column tail.

Applied to the singleton exclusion stated in W51’s variable-gap source for periodic repetitions of $C0^{q_1},\ldots,C0^{q_m}$ with every $q_i\ge7$, this implies that an eventually $p$-periodic singleton column cannot contain such a legal factor of length $p$ or more after its onset. Since each block lasts at least 13 ticks, **$\lceil p/13\rceil$ complete consecutive blocks suffice**. The argument with two coincident cut residues among $p+1$ cuts is valid and gives the weaker bound of $p$ blocks.

Both bounds are sharp for the language implication. For $p\ge14$ put $h=\lceil p/13\rceil-1\ge1$ and $e=p-1-13h\ge0$. Form the cyclic word
$$
(C0^{7+e})(C0^7)^{h-1}1.
$$
It has length $p$ and contains $h$ complete legal blocks occupying its first $p-1$ ticks. At the seam its final 1 followed by the first three bits of $C$ creates 1101. This factor is impossible in an infinite legal concatenation: its only adjacent ones are the last two bits of a core and the next seven ticks are white. The seam is the unique occurrence of 1101 per period, so the example also has least period $p$. These are abstract periodic binary words witnessing optimality of the combinatorial inference; their realization as singleton columns is not assumed. For $1\le p\le13$ one complete block already meets the threshold.

A long block starting before the onset requires a separate alignment argument. The factor beginning at $T\ge N$ is the hypothesis used here. [W51 variable-gap theorem and proof](../ranked13/Rule30GapInstances.lean)
