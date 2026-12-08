# Positions of the extremal rank-44 gaps

Let $D$ be the 40-prime product in `four-large-prime-family.json`. For four distinct additional primes $q_i\ge307$, put $N=D\prod_i q_i$. Write $S\subset\mathbb Z/N\mathbb Z$ for the starting positions of gaps of length 616 between successive units. The complete extremal-core enumeration fixes the two possible phases on the primes of $D$. In each phase the four large primes can be assigned in any order to the four free half-indices. Thus $S$ has 48 elements. The periods and counts below are taken modulo the radical $N$. A modulus with repeated prime factors repeats the same pattern.

| Number of representations of a nonzero lag $d=x-y$ | Number of lags |
|---:|---:|
| 1 | 48 |
| 2 | 888 |
| 4 | 108 |

There are 1,044 nonzero lags and the additive energy of $S$ is 7,632. There is no nonconstant three-term arithmetic progression. There are exactly 384 four-point parallelograms and 18 eight-point affine cubes, counted as vertex sets. No affine cube with four nonzero directions occurs.

## Coordinates and differences

Write $H=\{134,153,168,194\}$ and choose the phase on the 39 odd core primes given by the stored half-rows. In the positive orientation each large-prime coordinate of a gap start is $-2h_i\pmod {q_i}$, where $i\mapsto h_i$ is a bijection onto $H$. Reflection acts on whole starts by $x\mapsto-616-x$. Call the two core residues $a,b\pmod D$. In odd core row ($p,r$) they coincide exactly if $2r\equiv308\pmod p$. The 39 explicit pairs give this equality only at $p=3$. Both starts are odd, so $\gcd(a-b,D)=6$. The three classes $0,a-b,b-a$ are distinct modulo $D$.

The six positive differences in $H$ are 15,19,26,34,41,60. Its ten unordered sums with repetition are 268,287,302,306,321,328,336,347,362,388. Within either comparison the extreme values differ by at most 120, so each large-prime coordinate distinguishes the integer difference or sum, after dividing by 2 and removing constants. Distinct signs of a nonzero same-orientation difference recover its ordered endpoints. A cross-orientation coordinate recovers an unordered pair.

For same-orientation starts let $f$ be the number of large labels with the same assignment. A nonzero difference fixes the ordered pairs at the other labels. Exactly $f!$ common assignments remain. Reflection and reversal give the same possible difference vectors in the other orientation. Thus the total representation count is $2f!$. A permutation of four objects has $f=0,1,2$ fixed points in 9,8,6 cases, respectively. Including both orientations gives 432,384,288 ordered pairs of these types. They yield 216,192,72 distinct lags, respectively.

For two opposite orientations, draw the four labelled unordered pairs as edges on $H$. The graph is a union of cycles, with loops and double edges allowed. Each input symbol must occur once on each side. A loop has one orientation. Each non-loop cycle has two orientations, including the two choices of which labelled parallel edge points each way on a 2-cycle. For a fixed direction of crossing, the relative permutation has 0 non-loop cycles in one case, 1 in twenty cases and 2 in three cases. There are $24,240,18$ distinct lags of multiplicity $1,2,4$ in this direction. Reversing the direction gives a disjoint class modulo $D$. Adding the within-orientation counts gives the table. The zero lag contributes $48^2$ to the energy.

## Progressions and cubes

Project a purported three-term progression to its core residues. Its three points must use one orientation, since the difference $a-b$ has order $D/6>2$. In every large-prime coordinate the equation reduces to equality of two unordered sums in $H$, one of which repeats its summand. Thus the three coordinate values are identical. The Chinese remainder theorem shows that the progression is constant.

Every start is odd. A difference of two starts cannot have order 2, since $N/2$ is odd. The trivial solutions to $x+y=z+w$ number $2|S|^2-|S|=4560$. The other solutions have four distinct entries by progression-freeness. Each four-point parallelogram has exactly one equality of pair sums and contributes eight ordered solutions. This gives $(7632-4560)/8=384$.

In an affine cube with nonzero directions, at most one direction switches the two core residues. Indeed, two directions switching the orientation from the base would place their common opposite corner at $2b-a$ or $2a-b$, which is outside the two core residues. In a face wholly in one orientation, equality of pair sums forces the unordered coordinate pairs in $H$ to coincide. At any large label at most one of the two directions can change that coordinate. Internal directions consequently have pairwise disjoint supports on the four labels. Moving to a different permutation changes at least two labels. There are at most two internal directions, so the maximum dimension is three.

An internal square therefore swaps two disjoint pairs of labels. Each of the three pair partitions contributes six orbits of size four in the positive orientation, yielding 18 squares. A three-dimensional cube must have a positive square of this form and one direction switching orientations. At each label the changing internal edge has two distinct values; their ordered difference uniquely fixes the two reflected endpoint values on the negative sheet in reversed order. Every label is changed by one of the swaps, so the negative square is uniquely determined. Conversely, reflect the positive square by $x\mapsto-616-x$ and pair each positive vertex with the reflection of its diagonally opposite vertex. Their displacement is constant because opposite vertices in the square have the same sum. This construction gives one cube for each of the 18 positive squares.

## Reproduction

`node extremal-starts.mjs` reconstructs the CRT positions for $q=307,311,313,317$, counts every ordered difference, checks the progression condition, and extends every possible cube from every base. Four distinct primes may be supplied as arguments. The same counts were independently reproduced by a symbolic enumeration of all 48 marked orientation-permutation pairs for the difference calculation and by direct CRT enumeration with three different four-prime choices.
