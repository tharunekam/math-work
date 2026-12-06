# A dyadic Sidon block family through scale 116

For every $0\le j\le116$, one joint construction places $k_j=\lceil 2^{j/2}/(j+2)^2\rceil$ points in $[2^j,2^{j+1})$. Every positive difference between two points of a block occurs only once among all such within-block pairs. The 117 blocks have **73,805,285,655,489 points** altogether. The last has **20,700,256,833,648 points**. This is a finite case of the registered block hypothesis. The arbitrary-scale hypothesis and the Erdős 39 root remain open.

## The prefix and the common ruler

Use the increasing greedy seed through scale 22. At each scale, accept a point if its new differences avoid every previously used difference. The seed's maximum diameter is 29. For each ordinary band below use the ruler $T_i=2qi+(i^2\bmod q)$, $0\le i<q$. Assign consecutive, disjoint runs of the required lengths to its scales in increasing order. Translate the first mark of each run to $2^j$. A positive difference in this ruler is at least $q+1$. Equality of two differences forces equal index differences by the $2q$ high digit, and reduction modulo the odd prime $q$ then recovers both indices. The checker recomputes every span from the two endpoint residues. [Earlier band construction](band-rulers.md)

| Scales | Prime $q$ | Indices used | Maximum diameter through band |
|---|---:|---:|---:|
| 23–28 | 67 | 64 | 2,413 |
| 29–41 | 3,067 | 3,065 | 4,918,589 |
| 42–67 | 9,411,937 | 9,411,931 | 48,030,337,572,685 |

Write $W=48{,}030{,}337{,}572{,}685$. For all subsequent scales use $S_i=pi+r_i$, where $p=80{,}000{,}000{,}000{,}117$, $0\le i<p$, and $r_i=i^2\bmod p$ lies in $[0,p-1]$. The checker verifies $p\equiv1\pmod4$ and the primality certificate with witness 3 and factorization $p-1=2^2\cdot7\cdot17\cdot67\cdot2{,}508{,}466{,}073$.

Each new block will occupy fresh indices and have residue spread $d<p/2$ with $p-d>W$. Its positive mark differences exceed $W$ because $S_i$ is increasing and $S_i-S_j\ge p-d$ for $i>j$ in that block. If two new within-block differences are equal, the difference of their residue increments is a multiple of $p$ with magnitude strictly less than $p$. Thus their index differences agree. Reducing modulo $p$ gives $(i-j)(i+j)=(u-v)(u+v)$. Cancelling the common nonzero difference and using the invertibility of 2 recovers $i=u$, $j=v$. This works when the two blocks occupy different residue intervals. Translating each block's smallest mark to $2^j$ preserves all its differences. Distinct within-block positive differences also give the Sidon property, including sums with a repeated term.

## Three initial runs and the window stages

For scale 68 take the first $k_{68}$ indices. For scale 69 take the last $k_{69}$. Their residues run respectively through squares of $0,\ldots,k_{68}-1$ and squares of $k_{69},\ldots,1$. For scale 70 set $c=(p-1)/2$ and use $i=c+t$ for the $k_{70}$ consecutive integers starting at $t=-\lfloor k_{70}/2\rfloor$. Then $r_i=(3p+1)/4+t(t-1)$. The coefficient identity holds modulo $p$, and the checker verifies that the maximum at either endpoint is below $p$, so all these representatives are exact. The three index runs are disjoint.

| Scale | Points | Residue spread | Actual mark span |
|---:|---:|---:|---:|
| 68 | 3,506,096 | 12,292,702,149,025 | 280,487,612,293,112,362,140 |
| 69 | 4,819,680 | 23,229,315,302,399 | 385,574,296,771,248,600,044 |
| 70 | 6,628,036 | 10,982,718,618,342 | 530,242,800,000,762,224,025 |

All three mark spans are below $2^j$, and $p-d>W$ for each listed spread. For subsequent blocks partition the residues into three intervals with endpoints $\lfloor bp/3\rfloor$ for $b=0,1,2,3$. The largest possible within-third spread is $d=26{,}666{,}666{,}666{,}705$, which again satisfies $2d<p$ and $p-d>W$.

At scale $j$, partition the indices into consecutive windows of at most $D_j=1+\lfloor(2^j-1-d)/p\rfloor$ indices, and divide each window into its three residue classes by interval. Every cell of this partition has mark span at most $p(D_j-1)+d<2^j$. If $U$ indices have already been used on the current ruler, an adequate cell exists whenever

$$
p-U>3\lceil p/D_j\rceil(k_j-1).
$$

Choose the first adequate cell in window and interval order, and take its smallest $k_j$ unused indices. Across scales 71–92 the least excess in this inequality is 5,853,469,999,925 at scale 71. By the end of scale 92 the current ruler has used 28,726,479,142 indices. From scale 93 onward, a single window covers every index.

## An elementary lower bound for each residue third

For $r\in\mathbb F_p$, set $\rho(r)=\#\{x:x^2=r\}-1$. Thus $|\rho|\le1$ and $\sum_r\rho(r)=0$. Its complete cyclic correlations satisfy

$$
\sum_r\rho(r)\rho(r+d)=
\begin{cases}p-1,&d=0,\\-1,&d\ne0.\end{cases}
$$

To see this, add $p$ to the left side to count pairs with $y^2-x^2=d$. The bijection $(x,y)\mapsto(y-x,y+x)$ gives $p-1$ pairs when $d\ne0$ and $2p-1$ when $d=0$.

Let $I$ be any cyclic interval and $H=a^2\le p$ for a positive integer $a$. Shifting $I$ by $h$ positions changes its $\rho$-sum by at most $2h$. Summing that estimate over $0\le h<H$, then applying Cauchy–Schwarz, gives

$$
H\left|\sum_{r\in I}\rho(r)\right|
\le H(H-1)+
\sqrt{|I|\sum_{r\in\mathbb F_p}\left(\sum_{h=0}^{H-1}\rho(r+h)\right)^2}
=H(H-1)+\sqrt{|I|H(p-H)}.
$$

The equality evaluates the squared sum using the complete correlations and the distinctness of the $H$ shifts. Dividing by $H$ and using $|I|\le p$ bounds the discrepancy by $H-1+p/a$. Take $a=32{,}768$. The integer allowance $a^2-1+\lceil p/a\rceil$ is 3,515,148,074. Each residue third therefore contains squares of at least $\lfloor p/3\rfloor-3{,}515{,}148{,}074$ indices counted by their distinct index values. Subtracting even the total used in all three thirds through scale 92 leaves at least **26,634,425,039,489 fresh indices in each third**.

| Third | Assigned scales | Required indices |
|---:|---|---:|
| 0 | 116, 109, 107, 105, 100, 98, 95, 93 | 24,593,094,419,789 |
| 1 | 115, 112, 110, 106, 103, 101, 97, 96 | 24,586,439,888,243 |
| 2 | 114, 113, 111, 108, 104, 102, 99, 94 | 24,597,015,453,222 |

The assignments process the remaining scales from largest to smallest, choosing the least-loaded third with the lowest index in a tie. Each third has at least 2,037,409,586,267 spare indices even under the conservative occupancy bound. Assigning unused indices in increasing order within a third completes the construction.

The standard-library checker rebuilds the seed, verifies the primes, checks all spans, validates each window inequality and final load, and tests the complete correlations and 20,277 within-third positive differences across smaller primes. The population estimate above supplies the proof for the large prime. The checker uses integer bounds without materializing trillions of marks. [Executable certificate](third_ruler.py)
