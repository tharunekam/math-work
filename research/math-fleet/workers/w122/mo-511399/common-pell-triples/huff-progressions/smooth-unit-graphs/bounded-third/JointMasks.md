# Joint height masks and a periodic progression sieve

The complete first-fourteen-prime search with maximum coefficient $10^{12}$ was replayed with two exact filters. Both recover precisely the primitive model $(1,2,53)$ with inputs $1,8,12,25,840$. The supported-height condition and complete source enumeration are those in [FourteenPrime.md](FourteenPrime.md).

## Exact coverage

For each prepared region let $a=gA$, $b=gB$, and let the distinct candidate input heights be $t_i=h_i/g$. The third factor must satisfy
$$
1+c t_i=d_i y_i^2.
$$
The source supplies every allowed range of $y_i$. The scanner selects the earliest successful row as its anchor. Every actual configuration with at least five distinct successful rows therefore appears in the suffix starting at that row.

At a modulus $M$, a row survives precisely when $1+c t_i$ belongs to the complete residue set $\{d_i z^2 \bmod M\}$. The improved filter intersects the sets of surviving row indices over all moduli. Every true row survives every intersection. A suffix with fewer than five surviving rows can consequently be rejected. Exact integer square tests are applied to the surviving rows, then the complete original row list is recovered for each hit.

For an anchor progression $y=y_0+t n$,
$$
c(n)=c(0)+2d y_0n+dt n^2.
$$
This integer polynomial is periodic modulo every divisor of $2520$ as a function of $n$. The wheel examines its residues modulo $72,5,7$, whose least common multiple is $2520$. It visits only the admissible index residue classes. A jump by $2520$ updates the coefficient by
$$
c(n+2520)-c(n)=2d\,y(n)\,2520+dt\,2520^2.
$$
The remaining seven moduli and the exact tests then apply as before. Unsigned 128-bit arithmetic contains the coefficient and square computations in the archived $10^{12}$ domain.

## Completed replay

| Quantity | Joint mask scan | Periodic scan |
| --- | ---: | ---: |
| Regions | 36,610 | 36,610 |
| Original progression terms covered | 816,564,923 | 816,564,923 |
| Progression terms actually visited | 816,564,923 | 63,490,017 |
| Survivors of all modular filters | 2,433 | 2,433 |
| Primitive survivors | 2,097 | 2,097 |
| Positive models | 1 | 1 |
| Recorded runtime in seconds | 250.956891 | 94.626845 |

Both completed native outputs matched the original published output byte for byte. The prepared input checksum and output checksum are in [joint-wheel-receipt.json](joint-wheel-receipt.json).

The two exact programs are [search-fourteen-joint.cpp](search-fourteen-joint.cpp) and [search-fourteen-wheel.cpp](search-fourteen-wheel.cpp). Their input is the complete prepared region file produced by the existing first-pair and preparation programs. [replay-joint-wheel.py](replay-joint-wheel.py) reconstructs that input from the pinned source archive and checks both outputs and every counter. This combined driver was assembled from the completed drivers during the native outage. Its full standalone rerun awaits native recovery.

The later coefficient-window runs were interrupted by the native environment outage. The completed coverage recorded here has maximum coefficient $10^{12}$.
