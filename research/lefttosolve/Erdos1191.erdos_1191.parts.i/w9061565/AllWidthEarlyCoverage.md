# A perfect difference set with many square-bounded representations at every large width

There exists an infinite Sidon set $A$ of positive integers with all three properties below.

- Every positive integer is a difference of two elements of $A$.
- For all sufficiently large integers $W$, at least $W/7{,}300{,}000$ positive integers $d<W$ have a representation $d=b-a$ with $a,b\in A$ and $b<d^2$.
- The lower limit of $A(x)\sqrt{\log x/x}$ is zero.

The second property is stronger than positive coverage along selected intervals of widths. The construction fixes the growth rate between successive dense blocks. It uses the elementary quadratic blocks and deletion argument in the [earlier W69 construction](https://github.com/tharunekam/math-work/blob/38ecde28295185987a03138499d10d1555ffb12c/research/lefttosolve/Erdos1191.erdos_1191.parts.i/LOCALIZED-BLOCKS.md), together with the least-missing-difference step from [W69's perfect-set construction](https://github.com/tharunekam/math-work/blob/38ecde28295185987a03138499d10d1555ffb12c/research/lefttosolve/Erdos1191.erdos_1191.parts.i/PERFECT-LOCALIZATION.md). This is a paper proof.

## Building one block

For an odd prime $p$ let $N=2p^2$ and take the $p$ marks $2pi+(i^2\bmod p)$ for $0\le i<p$. All marks lie in $[0,N)$. An increasing pair at index spacing $h$ has difference strictly between $2ph-p$ and $2ph+p$, so the difference determines $h$. Its residue modulo $p$ is $2hi+h^2$. Because $1\le h<p$, this determines the smaller index $i$. The block is therefore Sidon.

Begin with any such block translated by $2N$, using an initial prime large enough that $256\sqrt N\le N$. Maintain a finite Sidon set $F$ with $\max F<3N$ and $|F|\le2\sqrt N$. Let $d$ be its least missing positive difference. Since it has at most $\binom{|F|}{2}$ positive differences, $d\le 2N+1$. Put $Y=2\max F+2d+1$, and add $Y,Y+d$. Their internal difference is new. All old–new differences exceed both every old difference and $d$. An equality between differences ending at the two different new marks would represent $d$ by old marks. Thus the intermediate set $F'$ is Sidon. It has at most $3\sqrt N$ points, and its maximum is at most $12N+4$.

By Bertrand's postulate choose a prime $100N\le p'\le200N$ and put $N'=2(p')^2$. In the next quadratic block, delete at most one endpoint per difference already represented by $F'$. Different pairs in the block represent different differences, so this costs at most $\binom{|F'|}2\le 9N/2$ marks. At least $p'/2\ge\sqrt{N'}/3$ remain. Write $T$ for them. Adjoin $2N'+T$. The old and new internal differences are disjoint and less than $N'$, while cross differences are larger than $N'$. Two equal cross differences would give either the same pair or a shared nonzero internal difference. This proves the union is Sidon. Its maximum is below $3N'$ and its size is at most $3\sqrt N+p'\le2\sqrt{N'}$, preserving the inductive bounds.

Taking the increasing union gives a Sidon set; any proposed collision would occur at a finite stage. Each stage represents its current least missing difference. The least missing positive integer strictly increases, so eventually every positive integer is represented.

## Coverage between successive widths

Consider any completed block of scale $N$, with $M$ retained points, $\sqrt N/3\le M\le\sqrt N$. For $1\le W\le N$, partition $[2N,3N)$ into $J=\lceil N/W\rceil\le2N/W$ consecutive bins of at most $W$ integers. Cauchy–Schwarz gives at least
$$
\frac12(M^2/J-M)\ \ge\ W/36-\sqrt N/2
$$
distinct positive differences below $W$ from pairs in the same bin. Discard the differences $d\le\sqrt{3N}$, of which there are fewer than $2\sqrt N$. Every remaining pair has larger endpoint less than $3N<d^2$. For $256\sqrt N\le W\le N$, the retained count is at least $W/100$.

Successive parameters satisfy $20000N^2\le N'\le80000N^2$. Hence $256\sqrt{N'}<73000N$. For a width $N\le W<256\sqrt{N'}$, all the differences counted at $N$ continue to qualify at $W$, since the endpoint test depends on $d$ alone. They number at least $N/100\ge W/7{,}300{,}000$. This proves the stated lower bound at every sufficiently large width.

## Critical counting function

At $x=2N'-1$, the union contains precisely the intermediate set $F'$ below or at $x$. Later least-missing pairs and later blocks are larger. Therefore $A(x)\le3\sqrt N$, while $x$ lies between $40000N^2-1$ and $160000N^2-1$. It follows that $A(x)\sqrt{\log x/x}=O(\sqrt{\log N/N})$ along these $x$. Nonnegativity gives lower limit zero.

This example establishes that positive lower density of square-bounded representations is consistent with the zero-liminf conclusion, even for a perfect difference set. It supplies a test case for arguments about the remaining regime.

For every fixed $1<\alpha<\beta<2$ there are nevertheless arbitrarily large widths $W$ with no marks at all in $[W^\alpha,W^\beta)$. After the filler pair the old maximum is at most $12N+4\le16N$. Choose an integer $W$ strictly between $(16N)^{1/\alpha}$ and $(2N')^{1/\beta}$. Such widths exist for every sufficiently large stage because $N'\ge20000N^2$ and $\beta<2\alpha$. The preceding marks are then below $W^\alpha$, and the next block and all subsequent marks lie at or above $W^\beta$. This exhibits a distinction between the square cutoff for each difference and a polynomial band for both of its endpoints at a testing width.
