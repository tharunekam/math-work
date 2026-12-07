# One bounded real dilation grafts every infinite donor onto an arbitrary seed

Fix $h\ge2$ and a nonempty $m$-site $B_h$ seed $F\subset[0,T]\cap\mathbb Z$. There are an integer $C=(h+1)(T+1)$ and a positive rational $\lambda$ such that **for every finite or infinite integer $B_h$ set $B\subset\mathbb N_0$**
$$F\ \cup\ \{C+\lfloor\lambda b\rfloor:b\in B\}\quad\text{is }B_h.$$
The seed coordinates are kept exactly, every donor site is used, and the sorted donor stays in the same order. The dilation satisfies
$$\lambda\le32h\left(1+\binom{\binom{m+h-1}{h-1}}2\right).$$
In particular this bound depends only on cardinality, even for an arbitrarily large seed diameter. The translation is paid only once. The dilation may be chosen in a set of positive length in any dyadic interval $[L,2L]$ with $L\ge16h(1+|D|)$, where the actual finite difference set $D$ is given below.

## Excluding resonances uniformly over all donor differences

For $1\le k\le h$, set $S_k=kC+(h-k)F$, with $0F=\{0\}$. Write $S=\bigcup_kS_k$ and let $D$ be the positive differences in $S-S$. The intervals $[kC,kC+(h-k)T]$ separate the count labels: points of different $S_k$ are at distance greater than $h$. Counting old multisets gives
$$|S|\le\sum_{j=0}^{h-1}\binom{m+j-1}j=\binom{m+h-1}{h-1},\qquad |D|\le\binom{|S|}2.$$

For each positive $d\in D$, discard the slopes in $[L,2L]$ at distance at most $h/z$ from $d/z$, for every positive integer $z$. This removes length at most $12h$ per $d$, independently of its magnitude. If $d<L$, the only possible $z$ is 1 for $L\ge2h$. If $d\ge L$, all relevant $z$ satisfy $d/(4L)\le z\le3d/(2L)$, so the sum of $1/z$ over them is at most 6. Each forbidden interval has length $2h/z$. At most $12h|D|$ of the length-$L$ slope interval is removed. The complement contains an open interval, since there are only finitely many relevant pairs $(d,z)$. Choose any rational $\lambda$ in such an interval. In particular
$$|d-\lambda z|>h\quad(d\in D,\ z\in\mathbb N_{>0}),\qquad \lambda>h.$$

Consider two physically equal $h$-sums in the graft. Purely old sums are at most $hT$; every sum using a donor contains a site at least $C>hT$. If both sums have donors, let $k,\ell\ge1$ be their counts and let $s\in S_k$, $s'\in S_\ell$ be the old sums including the count translation. Let $z$ be the difference of their original unscaled donor sums. The individual floor errors are in $(-1,0]$, so
$$|\lambda z-(s'-s)|<h.$$
If $z\ne0$ and $s'=s$, this violates $\lambda>h$. If $z\ne0$ and $s'\ne s$, the resonance exclusion and the reverse triangle inequality again give a contradiction. Hence $z=0$. Counts cannot differ by the separation of the $S_k$. With equal counts $k=\ell$, equality of original donor sums gives equality of their multisets by the lower-order uniqueness of $B$. Their floor errors agree termwise, so the old sums agree as well and the $B_h$ seed identifies their multisets. This covers repeated summands and the case $k=\ell=h$.

## Consequences for finite and infinite cubic deadlines

For the $j$-th site $b_j$ of the donor and the combined row $a$, the identity is
$$a_{m+j}=C+\lfloor\lambda b_j\rfloor.$$
Hence $\limsup_n a_n/n^h=\lambda\limsup_j b_j/j^h$ and the same equality holds for $\liminf$, in the extended reals. Any finite bound on the asymptotic critical price can be transferred to any $m$ prescribed sites with a factor depending only on $m,h$. For finite rows one has the pointwise bound $a_{m+j}\le C+\lambda b_j$, with the same $\lambda$ for all lengths and all donor rows.

The same proof allows an integer rounding map with errors of either sign bounded by $R\ge1$. Replace the margin $h$ in the resonance estimate by $2hR$, and take $C>hT+2hR+R$. Then every rounding map $b\mapsto C+\lambda b+\epsilon_b$ with integer outputs and $|\epsilon_b|\le R$ preserves the conclusion for the same good $\lambda$. The physical ordering follows from $\lambda>2hR$.

## Why a height bound on rational slopes is impossible

Take $F=\{0,D\}$, where every integer from 1 to $K$ divides $D>0$. For any positive rational dilation $\lambda=u/v$ in lowest terms with numerator $u\le K$, the two-site donor $B=\{0,Dv/u\}$ gives a scaled donor difference exactly $D$ even after taking floors. If the donor is placed beyond $F$, the resulting two old and two new sites give a nontrivial equality of mixed pair sums. It also violates every higher-order uniqueness condition by padding. Thus no uniform bound on the numerator, in particular no bound on an integer dilation, can give this universal-donor statement even when $|F|=2$. The magnitude bound on the selected rational $\lambda$ remains uniform.

## A quadratic cardinality lower bound in order three

For $k\ge2$, let $V=\{0,\ldots,k-1\}\cup\{k,2k,\ldots,k^2\}$. Its positive differences contain every $j\in[1,k^2]$: write $j=rk-s$ with $1\le r\le k$ and $0\le s<k$. Take pair gaps $g_i=2k^2+v_i$ for the distinct $v_i\in V$. Make a seed from pairs $\{w_i,w_i+g_i\}$, choosing $w_i=M4^i$ with $M>9k^2$. Equality of two triple sums identifies all counts per pair by reduction modulo $M$ and the carry-free base-4 expansion of their integer quotients. After cancelling the common choices, an equality of the low offsets would require a nonzero signed combination of gaps with the sum of the absolute coefficients at most three. One gap is smaller than the sum of any two and all gaps are distinct, so this is impossible. The resulting $4k$-site set is $B_3$.

Every positive gap difference $g_i-g_j$ is a difference of two true pair sums, $(w_i+g_i)+w_j-w_i-(w_j+g_j)$. Thus its set $2F-2F$ contains $[1,k^2]$. For the donor $\{0,1\}$ any dilation with $1\le\lfloor\lambda\rfloor\le k^2$ produces a mixed triple collision, independently of the translation that puts both new sites after $F$. Slopes below one fail to retain both donor sites. Consequently a universal rounded dilation for every third-order seed of size $m=4k$ must have worst-case magnitude at least $k^2+1$. This leaves a gap between quadratic necessity and quartic sufficiency in $m$.

For the finite version in which the donor is translated without dilation and an explicitly controlled subset of it is retained, see [ComparableDiameterGraft.md](ComparableDiameterGraft.md).
