# Which center bits the moving-edge period data force

Let $X_t=F^t(1)$, with $F(x)=x\mathbin{\mathrm{xor}}((2x)\mathbin{\mathrm{or}}(4x))$ in the right-edge frame. Write $R_j(t)=\operatorname{bit}_j(X_t)$ and $c_n=R_n(n)$. A depth $j>t$ is a strictly western physical site at age $t$; depths $j>2t$ are outside the singleton cone.

For $H=2^k$, let $d_k$ be the first positive black depth in $X_H$. Write $Q_j$ for the least period of the prefix through depth $j$. The sponsor proves that $Q_j$ is also the least period of $R_j$, all these periods are powers of two, $Q_j$ equals $Q_{j-1}$ or $2Q_{j-1}$, the first depth with $Q_j>H$ is $d_k$, and $1\le d_k\le 2H-1$. At this first depth the digit complements under a shift by $H$. Also $Q_j>\lfloor(j+1)/2\rfloor$ for $j\ge1$. The moving-frame odometer description is due to Coven, Pivato and Yassawi. [RightPeriods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean) · [ConeCube](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30ConeCube.lean) · [Odometer](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/equivalents/Rule30Equivalents/Odometer.lean)

## An exact singleton observation at every overshoot

Fix $H\le n<2H$. At age $s=n-H$, the depth-$n$ site has physical coordinate $-H$, strictly west of the cone because $s<H$. Thus $R_n(n-H)=0$.

- If $n<d_k$, the digit $R_n$ has period dividing $H$, so $c_n=0$.
- If $n=d_k$, its shift by $H$ complements the bit, so $c_n=1$.
- If $n>d_k$, the prefix through $n-1$ has least period $q=Q_{n-1}\ge2H>n$.

In particular, if $d_k\ge H$, the first black center age at or after $H$ is exactly $d_k$. For any eventually periodic candidate with period $p$, onset $N$ and at least one black phase, each dyadic $H\ge N$ satisfying $d_k\ge H$ must obey
$$
d_k-H=\min\{s\ge0:c_{H+s}=1\}\le p-1.
$$
For large $k$, the candidate prescribes a fixed delay for each residue class of $2^k$ modulo $p$. The first computed $d_k$, for $H=1,2,4,8,16,32,64,128$, are $1,3,4,6,7,9,15,16$. These initial values provide no evidence of infinitely many positive overshoots.

## An exact obstruction for triangular coordinate arguments

Choose **arbitrarily** a proposed bit $b_n$ at each index $n>d_k$ of every shell $H\le n<2H$. There is a single seed-fixing triangular isometry $J$ of binary sequences such that the conjugate map $J F J^{-1}$ has all the following properties on its seed orbit:

1. At every age it agrees with the genuine singleton at **every strictly western cell**. Both outer black endpoints and the finite cone are preserved.
2. It has the same prefixes' exact return periods, the same individual right diagonals' least periods and the same first interior black depths $d_k$ at dyadic times.
3. Its center at each selected $n$ is the prescribed $b_n$. One may keep any chosen finite moving-edge collar unchanged by making no changes at those depths.

Here a triangular isometry has the form
$$
(Jx)_n=x_n\mathbin{\mathrm{xor}} h_n(x_0,\ldots,x_{n-1}).
$$
Every such map has an inverse obtained by reading the coordinates in order; agreement through each depth is preserved in both directions. The conjugate retains triangular invertibility. Its physical local rule generally changes and can read farther east than one cell.

**Construction.** Use $h_n=0$ for every unselected depth. At a selected depth put $q=Q_{n-1}>n$. The genuine lower prefixes at times $0,1,\ldots,q-1$ are all distinct: they form one orbit of a permutation with least period $q$. Choose the value of $h_n$ on the prefix at phase $n$ to give the requested center bit. Use zero on all other prefixes except for the auxiliary preservation choice below. This isolated modification occurs along the orbit only at ages $t\equiv n\pmod q$, all at least $n$. Thus the seed is fixed and at every age $t<n$ this western bit remains genuine. Defining all these functions on the original coordinates gives one simultaneous isometry even when infinitely many digits are selected.

The exact prefix return periods are invariant under $J$. So are $d_k$, the first depths differing between $X_H$ and the fixed seed. To preserve the individual digit periods as well, first consider $Q_n=2q$. The genuine digit complements at $q$, and the added correction has period $q$, so the complemented shift and least period $2q$ survive. When $Q_n=q$ and $q\ge n+2$, also permit a correction on the earliest phase $r=n+1$. Choose the corrected value there opposite to its value at $r+q/2$ modulo $q$. The paired phase is distinct from both $n$ and $r$, since the selected depths start at $n\ge5$ and $q\ge8$. This destroys any period $q/2$ and preserves the period $q$, hence preserves the least period exactly. The auxiliary change leaves every western cell untouched because its first possible occurrence is $r=n+1$. If the wanted center bit already agrees one can take $h_n=0$ throughout.

The remaining case has $q=n+1$, a power of two. Write $n=2u-1$, so $u=q/2$. The genuine depth-$n$ bits at times $0,u$ differ: the first is white, the second is the always-black cell immediately inside the true left endpoint at age $u$. Both ages are earlier than $n$ and are unchanged. This rules out $q/2$ without an auxiliary correction. Directly, the first four positive depths cannot be selected: $d_0=1,d_1=3,d_2=4$.

**Converse in this class.** If a triangular map $J$ fixes the seed and preserves all genuine strictly western cells at all ages, its correction at depth $n$ along the true orbit is a function of the lower-prefix phase and hence has period $Q_{n-1}$. When $Q_{n-1}\le n$, its value at time $n$ equals its value at the earlier time $n-Q_{n-1}$, where the depth-$n$ site is strictly western and unchanged. Therefore it cannot modify $c_n$. For $H\le n<2H$ these are exactly $n\le d_k$. This identifies both the fixed and freely assignable portions of the diagonal for this particular comparison class.

There are arbitrarily long free intervals on the **actual** singleton. Antipov's checked white-run estimate gives $5L+6\lfloor\log_2 a\rfloor\le5a+40$ for a nonempty center white run of length $L$ starting at $a\ge4096$. When $H<d_k$, apply it with $a=H$ and $L=d_k-H$, giving $d_k\le2H+8-6k/5$. When $d_k\le H$ the same upper estimate is immediate for $k\ge12$. Each shell therefore ends in at least $6k/5-9$ freely assignable ticks for $k\ge12$. In particular a triangular conjugate preserving the listed data can realize arbitrary prescribed binary words on intervals of unbounded lengths. If one separately proved $d_k<H$ eventually, all center bits after a finite time could be reassigned in this class. Neither that dyadic-depth bound nor an all-period conclusion for the original local rule is proved here. [Antipov's WhiteRunLogMargin](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30WhiteRunLogMargin.lean)

The sponsor's exact carry identity gives information beyond these period invariants: for $0<r<H$, at age $H+r$ the genuine center is a particular western bit of row $H$ XOR a Lucas-submask sum of high-band coefficients. A conjugacy changing the center while fixing that entire west row has necessarily lost the original high-band relation or its actual coefficient values. The barrier above isolates a reason that the edge odometer and even all its level periods alone cannot determine the diagonal. [SameAgeLucasCarry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30SameAgeLucasCarry.lean)

## A one-coefficient test for any proposed period

At $r=2^i$ with $i<k$, the nonzero submask sum has just the index $r$. The genuine carry identity simplifies to
$$
A(k,i):=x_{2^k}(-2^i)\mathbin{\mathrm{xor}}\operatorname{band}(k,2^k+2^i,2^i)=c_{2^k+2^i}.
$$
For a proposed eventual period $p=2^v m$, $m$ odd, put $L=1$ if $m=1$ and $L=\operatorname{ord}_m(2)$ otherwise. For $i\ge v$, $i<k$, and $2^k\ge N$, the right side depends only on $i\bmod L$ and $k\bmod L$. This follows from congruence of the two age residues modulo both $2^v$ and $m$. The late matrix must therefore be constant for a dyadic period, and separately periodic in its two exponents for every period. Each comparison uses a western bit in a genuine dyadic row and a single genuine high-band coefficient. Exhibiting violations for all periods would require additional information about these coefficient values; the triangular inverse has not supplied it. [SameAgeLucasCarry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30SameAgeLucasCarry.lean)

Computing the band directly from its defining submask transform would simply reread the target. Indeed the four submasks of $2^k+2^i$ are $0,2^i,2^k,2^k+2^i$, and the first two depth-$(2^k+2^i)$ samples are outside the initial cone. The independent route is the sponsor's `band_step` recurrence in depth (including its bitwise-union convolution), or another structural argument for those coefficients. The sparse identity alone does not accelerate a computation or prove that the matrix fails the stated congruences.

For this sparse entry the independent recurrence does close on explicit input data. At a nonzero-index node $(D,v)$ with $2v<D$, `band_step` takes its other operands from depths $D-1,D-2$ and indices at most $v-1$. Each recursive node still satisfies the strict inequality. At the root $(D,v)=(2^k+r,r)$ it holds because $r<2^k$. The depth-zero-in-time inputs `band k j 0` therefore all have $2^k-r\le j\le2^k+r-1$, and `band_origin` reads those bits from the single genuine row at age $2^k$. In physical coordinates this is exactly the interval $[-r+1,r]$ as an upper bound on the inputs used. In particular the separate western bit at $-r$ never enters the carry, as also follows directly from left permutivity. This gives an evaluation without referring to $c_{2^k+r}$ and makes the remaining difficulty a statement about the known spatial row, rather than an independence assumption on coefficients.
