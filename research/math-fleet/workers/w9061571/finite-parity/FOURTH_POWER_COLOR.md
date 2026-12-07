# Sharp cutoff for a fixed coloring of the fourth-power roots

Let $(x,y,z)$ be an admissible A262982 triple, so $x^4+y\varphi(y)+z(z+1)/2=n$, with positive $y,z$ and nonnegative $x$. For every $79{,}026\le n\le1{,}000{,}000$ except the singleton $90{,}285$, two admissible triples can be chosen with fourth-power roots of different colors. One color consists of

$$
\{1,3,4,7,10,12,14,15,16,19,21,22,23,25,26,27,29,31\}.
$$

The other color consists of its complement in the integers from 0 through 31. Thus the entire upper part $100{,}001\le n\le1{,}000{,}000$ of the registered step has a single two-color certificate.

The lower limit 79,026 is sharp among fixed colorings of the fourth-power root on this finite range, with 90,285 omitted throughout. There is no coloring that also covers 79,025 while retaining all the later inputs. The negative certificate uses 182 input integers. Each gives an explicit set of available fourth-power roots, and a valid coloring must assign both colors to that set. If every member except one has the same color, the remaining member is forced. Because exchanging the two colors preserves the conditions, it suffices to assign color zero to root zero. The supplied binary case analysis splits only at as-yet unassigned roots. All 133 leaves contain a monochromatic constraint. The replay verifies both children at every split and checks the index of the original violated constraint at every leaf.

Run `node verify-fourth-power-color.cjs`. The program independently computes each of the 182 root sets by trial-division totients and the exact triangular discriminant test. The positive range uses a separate arbitrary-precision bitset convolution for the two colors. It covers all 920,974 required inputs and finds that 90,285 is the only omitted input in the interval. The finite upper coordinate bounds follow from `TOTIENT_CUTOFF.md` and the inequalities $x^4+2\le n$ and $z(z+1)/2+1\le n$.

This calculation strengthens the finite witness result. The Lean check for the registered R2.H1 source is tracked separately.
