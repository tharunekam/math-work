# All minimal finite witness bounds through one million

There are exactly 84 coordinatewise minimal triples of upper bounds $(X,Y,Z)$ that witness every applicable registered integer by two different triangular indices. Here the represented integer is $x^4+y\varphi(y)+z(z+1)/2$, with $0\le x\le X$, $1\le y\le Y$ and $1\le z\le Z$. The fifteen singleton cases and three cases with a single triangular index are listed separately in WITNESS_BOUNDS.md.

The sharp unrestricted bound on $x$ is 18. At $X=17$, the only missing integer is 992130. Of all its representations, the only one with $x\le17$ is $(0,573,1244)$. The representation $(18,534,1259)$ gives a different triangular index. At $X=18$, the unique minimal pair of remaining bounds is $(1388,1363)$.

The smallest total number of coordinate choices, measured by $(X+1)+Y+Z$, is 2136 at $(31,827,1277)$. Another minimal box retains $Y=827$ while reducing the fourth-power bound to 27 at $Z=1380$. These are counts of choices; the compiled memory and wall time also depend on the order of evaluation.

The two independent sweeps in optimal-witness-boxes.cjs agree on every slice $18\le X\le31$. In the first sweep, values of $y$ enter in increasing order; each integer retains its two least different $z$. The second sweep orders triples by $z$ and keeps the least $y$ from each distinct $z$ group. Across the fourteen slices each orientation visits 488,072,990 triples. The first stage separately checks every smaller $X$. Comparing the verified two-dimensional minima across increasing $X$ leaves 84 undominated boxes. Every coordinate is bounded a priori by $(31,1980,1413)$, as established in TOTIENT_CUTOFF.md, so enlarging a coordinate beyond its global maximum adds no valid representations and produces no further coordinatewise-minimal choice.

Run `node three-coordinate-bounds.cjs` to regenerate the structured result with the witnesses that force each boundary. These finite arithmetic calculations are independent of the registered Lean proof's pending whole-file checks.
