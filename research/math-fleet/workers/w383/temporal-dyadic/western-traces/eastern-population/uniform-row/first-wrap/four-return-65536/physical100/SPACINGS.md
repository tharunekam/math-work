# Seven first-wrap phases and their spacings

The complete physical 100-cell orbit leaves seven half-size classes modulo $P=2^{41}$. The 28 sums $a+b\pmod P$ with $a\le b$ in this set are all distinct. Thus, if four true agreeing circumferences form a rectangle $n,n+h,n+k,n+h+k$, then $2^{42}$ divides $h$ or $k$. At most one side of any higher-dimensional additive cube can fail this divisibility condition. The conclusion covers repeated corners and order-two spacings. The kernel checks the residue set and the modular implication. The verified finite singleton evolution supplies the necessary membership of actual agreeing circumferences. [Residue theorem](../SevenPhaseRectangles.lean) · [Full physical screen](FULL-PERIOD.md)

To see the implication, reduce the four half-sizes modulo $P$. The sums of the opposite corners agree. Uniqueness of the unordered pair says that the first corner agrees with one of its adjacent corners. This makes the corresponding half-spacing a multiple of $P$.

For $j$ distinct genuine agreements, sort the seven allowed phases on the circle and take the shortest consecutive $j$-point span, allowing wrap at $P$. Doubling to recover circumferences gives the following rigorous lower bounds.

| Number of agreements | Minimum span of their circumferences |
| ---: | ---: |
| 2 | 8 |
| 3 | 405,853,437,960 |
| 4 | 584,115,552,264 |
| 5 | 989,968,990,216 |
| 6 | 1,889,785,610,248 |
| 7 | 3,023,656,976,392 |

In particular, every interval of one trillion successive positive circumferences contains at most five agreements. Each table entry is a minimum for the seven-class screen. Its attainment by true agreeing circumferences remains open.

Run `node spacing.js` to regenerate the complete pair-sum and cyclic span table from the complete physical result.
