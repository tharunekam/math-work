# First-wrap agreement at perfect-power circumferences

For a positive integer base $a$, the singleton line and the ring of circumference $a^2$ have opposite center bits at time $a^2$ unless $2^{21}$ divides $a$. In particular **every positive square circumference below $2^{42}=4,398,046,511,104$ gives opposite bits**. On the exceptional bases that remain possible, the eight published higher odd records give the following uniform upper Banach density bound:
$$d^*\{a\ge1:\text{first-wrap agreement at }a^2\}\le 3/2^{28}.$$
The estimates count integer bases. The center-frequency limit and the set of actual agreements in the remaining classes are open.

## The lower forty digits

Write an even circumference as $n=2m$. An odd circumference always gives opposite bits. For even circumferences the exact physical 92-site period calculation gives 28 possible residues of $m$ modulo $2^{40}$. Their nonzero valuations are $2,34,35,36,38$. Among the residues with odd valuation just two occur: $21\cdot2^{35}$ and $29\cdot2^{35}$. Both odd parts are 5 modulo 8. An integer square has even valuation and odd part 1 modulo 8. Thus for an agreement at $a^2$ the only possible rank-40 residue is $m=0\pmod{2^{40}}$. Its valuation condition gives $2^{21}\mid a$. The known short agreement at circumference 8 is outside the squares.

## Restrictions on lifts

The infinite gate at half-size zero is satisfied. Indeed the right-front row at time $i$ has support in positions at most $2i$, while the sampled bit is at position $2i+1$. For every published odd-record exponent
$$r\in\{40,42,46,49,53,55,56,57\}$$
at most one of the two lifts of any surviving half-size modulo $2^r$ can agree. Consequently $v_2(m)=r$ excludes a base outright: its first difference from the passing zero phase would be at a forbidden exponent.

More generally let $n=a^d$ with positive even $d$, and write $k=v_2(a)$, $t=dk-1$, $j=v_2(d)$. The lower screen requires $k\ge\lceil42/d\rceil$. On this fixed stratum $m/2^t$ is an odd unit raised to the $d$th power. Its residues are uniform in the subgroup $1+2^{j+2}\mathbb Z_2$. For a direct finite proof, on units modulo $2^h$ the kernel of the power map has size $2^{\min(h,j+2)-1}$. For $h\ge j+2$ this follows from $v_2(v^d-1)=v_2(v-1)+v_2(v+1)+j-1$ on odd $v$ (the exact integer inputs $v=\pm1$ satisfy the congruence automatically). The valuations of the two consecutive even numbers $v-1,v+1$ include one equal to 1, so the kernel is given by $v\equiv\pm1$ modulo $2^{h-j}$. The binomial factorization by successive squaring proves the valuation identity. The image lies in $1\pmod{2^{j+2}}$ and has its full size by kernel counting; for $h\le j+2$ the image has one element. This also proves uniformity of the fibres. All density bounds use only one fixed finite power-of-two period and hence hold on arbitrary long intervals of bases.

For $t$ outside the eight forbidden exponents, every odd record $r\ge t+j+2$ halves the upper bound on the allowed fraction of that stratum. For squares the contributions by base valuation, expressed with denominator $2^{38}$, are:

| $v_2(a)$ | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | at least 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper numerator | 1024 | 512 | 512 | 512 | 0 | 256 | 0 | 0 | 0 | 256 |

This sums to $3072/2^{38}=3/2^{28}$. At each non-agreement the signed line bit and signed ring bit sum to zero. Their combined signed average over square circumferences therefore has upper absolute Banach mean at most $3/2^{27}$.

| Exponent $d$ | Necessary power of 2 in the base | Upper density of agreeing bases |
|---:|---:|---:|
| 2 | $2^{21}$ | $3/2^{28}$ |
| 4 | $2^{11}$ | $7/2^{17}$ |
| 6 | $2^{7}$ | $19/2^{14}$ |
| 8 | $2^{6}$ | $9/2^{11}$ |
| 10 | $2^{5}$ | $1/2^{6}$ |
| 12 | $2^{4}$ | $17/2^{9}$ |
| 16 | $2^{3}$ | $17/2^{8}$ |
| 24 | $2^{2}$ | $17/2^{7}$ |
| 32 | $2^{2}$ | $1/2^{2}$ |

Run `node rank40-powers.js rank40-independent.json` using the archived physical rank-40 input. The checker extracts the square-compatible residues, computes all valuation decompositions in the table, and directly compares 65,520 low-modulus unit-power residue counts to the stated uniform fibres. The new argument concerns prescribed observation times and draws its record data from the previously credited Rowland list.
