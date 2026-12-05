# Triangular targets near the one-digit family with the same zero suffix

Let r≥1, X=10^r, H=5^r, and F=18X². The one-digit construction supplies genuine triangular inputs with difference number F. The triangular numbers nearest F are T(6X−1)=F−3X and T(6X)=F+3X. The second differs from F at exactly one digit. The other triangular numbers divisible by X are much farther away.

Specifically, the open interval

    ( F − (6X−H/2)(H−1) , F + (6X−H/2)(H−1) )

contains exactly those two triangular numbers divisible by X. This gives a gap of order X·5^r on either side of F after removing the two nearest targets. The half-width divided by the basic error 3X tends to infinity.

To see this, the set of nonnegative triangular indices j satisfying X | T(j) is determined exactly modulo 2X. The factors j and j+1 are coprime, so the two prime powers 2^(r+1) and 5^r dividing 2X must each divide one of them in full. Choosing a residue of 0 or −1 independently modulo each prime power gives precisely four classes by the Chinese remainder theorem. In particular j must be 0 or −1 modulo H. The center index 6X is a multiple of H. Hence all indices other than 6X−1 and 6X lie either at or below 6X−H, or at or above 6X+H−1. This applies to the indices under consideration, namely those with X | T(j).

At the lower endpoint, F−T(6X−H)=6XH−3X−H(H−1)/2. This exceeds (6X−H/2)(H−1) by 3X. At the upper endpoint, T(6X+H−1)−F=6XH−3X+H(H−1)/2, which is still larger. Strict increase of the triangular numbers now gives the assertion. The half-width exceeds 3X for every r≥1.

In particular, consider changing one of the zero digits of F in position t (the units position has t=0). If 9·10^t < (6X−H/2)(H−1), there is only one change that can make F triangular, namely changing position r from 0 to 3. For t<r, the possible positive change is at most 9X/10, less than the distance to the nearest triangle. For t≥r, the new value is divisible by X, so the interval result applies. Its only member above F is F+3X. The digit operation describes necessary arithmetic for a repair. Producing an input with the changed difference word remains open.

The companion checker constructs all four residue classes without enumerating through X. It checks the interval boundary with exact integers at r=1 through 500 and compares against direct enumeration at r=1 through 3.
