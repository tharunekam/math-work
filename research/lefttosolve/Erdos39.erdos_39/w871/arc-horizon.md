# A dyadic Sidon block family through scale 122

For every $0\le j\le122$, one joint construction gives a set $B_j\subseteq[2^j,2^{j+1})$ of size $k_j=\lceil2^{j/2}/(j+2)^2\rceil$. Every positive difference of a pair lying wholly in one block occurs exactly once across all such pairs. In particular, every individual block is Sidon. The **123 blocks contain 533,499,700,275,615 points**. The largest has **149,963,775,313,066 points**. The result establishes this finite restriction of the dyadic block hypothesis. The infinite hypothesis and Erdős 39 remain open.

## A prefix of bounded diameter

Construct the increasing greedy seed for $j=0,\ldots,22$, adding a point when its new positive differences avoid all the differences seen so far. For scales 23–28 and 29–41 use consecutive disjoint index runs on the ordinary rulers $2qi+(i^2\bmod q)$ with primes 67 and 3,067. Equality of two ruler differences gives equal index differences because the discrepancy of their low digits has magnitude below $2q$. Reduction modulo $q$ then recovers both ends of the pair. Distinct indices in a new band have gaps at least $q+1$, greater than the preceding diameter. Translating each chosen block to start at $2^j$ preserves its gaps. The arithmetic replay rebuilds the seed and checks every ordinary span. The maximum diameter through scale 41 is 4,918,589.

For scales 42–71 put $q=34{,}500{,}001$, $m=q(q-1)$, and take a primitive root $g$ modulo $q$. For $0\le i<q-1$ choose the residue $x_i\pmod m$ satisfying $x_i\equiv i\pmod{q-1}$ and $x_i\equiv g^i\pmod q$. A nonzero oriented difference determines $i-j\pmod{q-1}$ and $g^j(g^{i-j}-1)\pmod q$, recovering $j$ and then $i$. The cyclic ruler thus has unique oriented differences.

On the available $v$ marks put an edge between the ends of each difference forbidden by the blocks through 41. Each old positive difference identifies at most one undirected edge, since one orientation must realize its positive residue. There are at most $D=\sum_{j<42}\binom{k_j}{2}=716{,}791$ edges. Deleting one endpoint per edge gives an independent set of size at least $v-D$. In a uniformly random ordering, vertices that precede all their neighbors also form an independent set. Their expected number is $\sum_x(1+\deg x)^{-1}\ge v^2/(v+2D)$ by Cauchy–Schwarz. Thus an independent set of size

$$
A(v)=\max\left(v-D,\left\lceil\frac{v^2}{v+2D}\right\rceil\right)
$$

exists. Set $W=322{,}000{,}000{,}000{,}000$ and $b_j=\min(2^j,W+1,m)$. Averaging over starting points of circular arcs of $b_j$ consecutive residues puts at least $\lceil b_jA(v)/m\rceil$ independent marks in one arc. Unwrap it from its starting point. The increasing differences in this integer block represent the same oriented modular differences, including when the arc crosses zero. Remove just the $k_j$ selected marks from availability. Different selected blocks cannot repeat a positive difference because their underlying index pairs are disjoint.

The successful scale order is $71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,42,56,43,55,54,44,53,45,52,46,51,50,47,49,48$. The least surplus is 1,234 marks at scale 42, and 1,015,846 cyclic marks remain unused. Every prefix block has diameter at most $W$.

## A ruler with a separate slope and residue modulus

For scales 72–122 set

$$
p=570{,}000{,}000{,}000{,}029,\qquad c=376{,}000{,}000{,}000{,}000,\qquad h=c/2.
$$

For each block choose its own residue shift $u\pmod p$ and arc size $1\le w\le h$. From physical ranks $0\le i<p$, select only those with $z_i=(i^2-u)\bmod p\in[0,w)$. Give a selected rank the integer mark $ci+z_i$. The low digits may use different origins in different blocks. Differences within one block satisfy $z_i-z_j\equiv i^2-j^2\pmod p$, because that block's common shift cancels.

Marks within a block increase with rank since $c>h-1$. If two positive mark differences are equal, the difference between their low-digit increments is a multiple of $c$ with magnitude at most $2(h-1)<c$. Hence their index gaps agree as integers. Reduction modulo $p$ now gives $(i-j)(i+j)\equiv(a-b)(a+b)$. The common index gap is nonzero modulo $p$, so cancelling it and using the invertibility of 2 gives $i=a$ and $j=b$. Disjoint selected ranks therefore separate all new within-block pairs. Gaps across at least two ranks exceed $W$, since $2c-(h-1)>W$. Only adjacent physical ranks need an additional check against the prefix.

The replay certifies the primes by recursive multiplicative-order witnesses. For the final prime, 3 is a witness and $p-1=2^2\cdot13\cdot211\cdot51{,}950{,}419{,}249$.

## The first three blocks

- **Scale 72.** Use ranks $0,\ldots,k_{72}-1$ with $u=0$. Here $k_{72}=12{,}549{,}211$ and $(k_{72}-1)^2<h$. The adjacent gaps exceed $c$. The exact span is 4,718,503,117,482,671,624,100, below $2^{72}$.
- **Scale 73.** Put $a=(p-1)/2$ and use $i=a+t$ for the $k_{73}=17{,}277{,}159$ consecutive integers starting at $t_0=-\lfloor k_{73}/2\rfloor$. Since $p\equiv1\pmod4$, shift by $u=(3p+1)/4$. Then $z_i=t(t-1)$ throughout this run, as the endpoint maxima are below $h$. Adjacent gaps equal $c+2t\ge c+2t_0>W$. The exact span is 6,496,211,407,999,982,722,842, below $2^{73}$.
- **Scale 74.** Use the suffix $i=p-t$ for $1\le t\le L=50{,}237{,}941$, taking $u=0$ and retaining ranks with $t^2\bmod p<h$. The possible $t$ are the integers with $np\le t^2\le np+h-1$ for $0\le n\le4$. Intersecting these five square-root intervals with $[1,L]$ gives counts 13,711,309, 3,657,127, 2,677,848, 2,213,895 and 1,929,624. Thus 24,189,803 candidates supply $k_{74}=23{,}794{,}833$. The span is at most $c(L-1)+h-1<2^{74}$. As the physical rank increases from $p-t$ to $p-t+1$, the square changes by $1-2t$ before reduction. The low digit can fall by at most $2L-1$ because $2L-1<p$. Consequently every selected adjacent gap is at least $c-2L+1>W$.

The three runs are disjoint. Whenever a choice is required from a set of eligible ranks, one may take the least ranks in physical order.

## Short windows, scales 75–97

Reserve fresh consecutive windows starting at $i=k_{72}$. At scale $j$, take a window of length $n_j=\lfloor(k_j-1)p/h\rfloor+1$. Averaging the location of a circular residue arc of size $h$ gives at least $\lceil n_jh/p\rceil\ge k_j$ eligible ranks in some arc. Its block span is at most $c(n_j-1)+h-1<2^j$. Scale 75 has the least spare span, 406,768,874,957,161,709,568, measured below $2^j-1$.

The windows end before the centered run and leave the first unused physical rank beyond them at 442,741,535,554. For every rank in these windows, $2i+1<p-(h-1)$. Thus adjacent selected low digits must increase. Their difference is congruent to $2i+1$ and the negative representative is below $-(h-1)$. Their mark gap exceeds $c>W$. Only the selected ranks count as used in the next stage.

## Full windows, scales 98–122

Since $c(p-1)+h-1<2^{98}$, any rank subset admitted by one low-digit arc fits at every remaining scale. Process these scales from 122 down to 98. Initially $v=569{,}853{,}923{,}485{,}065$ physical ranks remain free. Set $d_0=c-W$ and choose $w=\min(h,v+d_0)$. For a circular residue arc of size $w$, delete one endpoint of each selected adjacent pair whose mark gap is at most $W$. This deletion concerns the current block only. The next stage removes just the $k_j$ ranks actually chosen.

Summed over all $p$ arc origins, the number of eligible free ranks is exactly $vw$. A bad adjacent pair has $z_{i+1}-z_i=-d$ with $d_0\le d\le w-1$. For each such $d$, $2i+1\equiv-d\pmod p$ determines one $i\pmod p$. For this $i$, there are exactly $w-d$ shifts making the two low digits lie in $[0,w)$ with that decrement. The physical rank $p-1$ has no successor, and an unavailable endpoint also eliminates a possible pair. Both effects only lower the count. Thus with $t=\max(0,w-d_0)$ the total bad-edge count over all arc origins is at most $t(t+1)/2$. Some arc contains a usable subset of size at least

$$
\left\lceil\frac{vw-t(t+1)/2}{p}\right\rceil.
$$

The least surplus over $k_j$ is **380,746,982,823** at scale 116. At that step $v=110{,}159{,}508{,}864{,}939$, $w=164{,}159{,}508{,}864{,}939$, and the guaranteed size is 21,081,003,816,471. After all 25 full-window allocations, 36,500,333,211,730 ranks remain unused. Choosing a least valid origin and then the least eligible subset makes each finite choice definite.

At every scale, translating the smallest selected integer mark to $2^j$ puts the block inside its prescribed dyadic interval. The checker uses exact integer and square-root arithmetic for all 123 sizes, the prefix order, each special run, each window width, and the final capacity inequalities. Run `python3 arc_horizon.py` beside `review_bands.py`. These finite arithmetic checks accompany the mathematical construction; Lean kernel verification of this 123-scale theorem is pending. [Executable certificate](arc_horizon.py)

## One finite Sidon set

For labels through 122 the signed tag $f(j)=(-1)^j j$ takes values from $-121$ through $122$. Encode each positive block element by $E(a)=487a+f(\lfloor\log_2 a\rfloor)$. From an encoded pair sum, its residue modulo 487 determines the sum of the two tags, since these tag sums lie in an interval of diameter 486. Subtraction then gives the ordinary pair sum. Together these two data determine the unordered block labels. Matching labels and a matching ordinary sum identify the unordered pair of inputs by the Sidon property within a block and the disjoint differences between blocks. Thus the 533,499,700,275,615 encoded marks form one finite Sidon set. This counting statement follows from the finite existence proof and does not require enumerating the marks. [Signed tag decoding](polynomial-code.md) · [Second construction with a different final prime](flexible-horizon.md)
