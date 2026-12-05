# Extending an arbitrary Sidon prefix with simultaneous rank bounds

Let $F$ be any finite Sidon subset of the natural numbers. Put $f=|F|$ and $B=\max(F\cup\{1\})$. Fix positive integers $n,w,m$. Let $s_m$ be the number of distinct positive differences of $F$ strictly smaller than $m$, and put $U=\max(nw,s_m+1)$.

There are at least $w^n$ different increasing Sidon lists $b_0,\dots,b_{f+n-1}$ beginning with the sorted $F$. Every list supplied by the construction satisfies, simultaneously for $0\le j<n$,

$$
 b_{f+j}<m+2B+8(3+6B/m)\,wU(j+1). \tag{1}
$$

All steps are deterministic except the final free choice of one mark per block, which parameterizes the family. The choice $m=2B+3$ makes the dilation factor less than six. Smaller $m$ may cut the deletion count sharply. In particular $s_1=0$.

## A cyclic ruler with forbidden differences removed

By Bertrand's postulate choose a prime $2U<p<4U$, including $p=3$ when $U=1$. Write $M=p(p-1)$ and choose a primitive root $g$ modulo $p$. For each $0\le i<p-1$, choose $c_i$ modulo $M$ with $c_i=i$ modulo $p-1$ and $c_i=g^i$ modulo $p$. These residues constitute a cyclic Sidon set. Indeed, an equality of two pair sums gives the sum of the corresponding field elements and also their product, by exponentiating the index-sum equality. The two roots of the resulting quadratic form a unique unordered pair, including when they coincide. The indices are therefore the same unordered pair.

Every nonzero modular difference of this ruler has at most one ordered representation. This follows by rearranging an equality of two differences into an equality of pair sums. For every positive difference $d<m$ of $F$ with $d\not\equiv0\pmod M$, delete one endpoint if its modular ordered representation exists. No distinct residues have difference zero. The remaining $t$ marks avoid every forbidden difference modulo $M$, in either orientation, and
$$
t\ge p-1-s_m\ge p-U>p/2,\qquad t\ge nw.
$$

A favorable cyclic rotation preserves these properties and controls every rank. Write $C$ for the surviving set of representatives in $[0,M)$. For $0\le k\le M$, let $S(k)=M|C\cap[0,k)|-tk$. Choose a minimizer $k_0$, reducing $M$ to zero if necessary. The function $S$ extends periodically to the integers because $S(M)=S(0)=0$. Rotating by $-k_0$ gives
$$
 M|(C-k_0)\cap[0,\ell)|-t\ell=S(k_0+\ell)-S(k_0)\ge0
 \qquad(0\le\ell\le M),
$$
where representatives of the rotated set are again in $[0,M)$. Its zero-based mark $a_i$ therefore satisfies $a_i<\lceil(i+1)M/t\rceil\le8U(i+1)$, using $M/t<2p<8U$.

## Adjoining the prefix

Set $K=3m+6B$, $r=m+2B$ and
$$
\phi(x)=K\lfloor x/m\rfloor+r+(x\bmod m).
$$
The map is strictly increasing and $\phi(x)\le(3+6B/m)x+r$. If two pair sums of images coincide, cancel $2r$. The two sums of low digits belong to $[0,2m-2]$ and agree modulo $K$, so they are equal; the two sums of quotients are then equal. Thus equality of image sums gives equality of the original sums, and the images are Sidon.

All old–old sums are at most $2B$, below every new mark. Mixed sums occupy residues in $[m+2B,2m+3B-1]$ modulo $K$. Before reduction, the new–new residues occupy $[2m+4B,4m+4B-2]$. The unwrapped portion is above the mixed range. Any wrapped portion ends at $m-2B-2$, below the mixed range. If this endpoint is negative there is no wrapped portion. This works for every $m\ge1$.

Equality of two mixed sums with distinct new summands would require an image gap equal to an old gap $d\le B$. Crossing even one block of width $m$ produces an image gap of at least $K-m+1>B$. Inside a single block the gap equals its original positive difference, which is strictly smaller than $m$. Its residue modulo $M$ was excluded from the rotated ruler. Consequently the entire union of $F$ with the images is Sidon, and $F$ is its initial segment.

Use the first $nw$ rotated marks in successive disjoint blocks of size $w$. From block $j$ choose any one mark and apply $\phi$. Its source rank is at most $(j+1)w-1$, proving (1). Different block choices give different lists. The proof also supplies the sharper version of (1) obtained by keeping the actual values of $p,t,M$ and the ceiling.

## Prescribed early ranks and a growing final window

Write $N=2^H$. Fix $D\ge1$ and let $0\le h<H$. Suppose a specified initial list $F$ of length $2^h+1$ already meets $a_{2^k}\le D(k+1)4^k$ for $0\le k\le h$. Set $n=N-2^h$, let $0\le J\le H$ be integral and let $w\ge1$ be integral. For all sufficiently large $H$ depending only on $D$, the following condition suffices:
$$
2^J w\max(Nw,4^h)\le DN H/100. \tag{2}
$$
There are at least $w^n$ continuations to rank $N$ preserving the entire prescribed list and satisfying the same coefficient-$D$ caps at every $H-J\le k\le H$.

Indeed, with $m=2B+3$, one has $B\le D(H+1)4^h$, $U\le\max(Nw,4^h)=V$, and every new mark at index $i$ is less than $4B+3+48wVi$. Here $s_m+1\le4^h$ for $h\ge1$; if $h=0$, $Nw\ge2$ suffices. Condition (2) gives $2^J\le DH/100$, so $J\le H/2$ and the first terminal index is at least $100N/(DH)$. Uniformly this exceeds $4D(H+1)+3$ for large $H$, ensuring $4B+3\le wVi$. At $i=2^k$ in the terminal window, $D(k+1)i\ge DHN/(2\cdot2^J)\ge50 wV$. Thus the required cap covers the new mark. Any terminal index within the prescribed list already meets its cap.

In particular, through $h=\lfloor H/2\rfloor$ an arbitrary capped prefix can coexist with a final window of $\log_2 H-O_D(1)$ levels. For $2^J=o(H)$ take $w=\lfloor\sqrt{DH/(100\cdot2^J)}\rfloor$, which tends to infinity. Then $N^{-1}\log(w^n)\to\infty$ uniformly over these prescribed prefixes. With $w=1$, (2) also permits a longer initial prefix when the terminal window is shorter. No conclusion about the intervening ranks is needed for these window statements.

## An elementary all-ranks corollary

Let $d_H$ be the minimum, over all increasing Sidon tuples through zero-based rank $2^H$, of $\max_{0\le k\le H} a_{2^k}/((k+1)4^k)$. For all $H\ge0$ the construction gives
$$
 d_H\le 104\,2^{H/2}/(H+1).
$$

For $H\ge2$, set $h=\lfloor H/2\rfloor$ and $u=2^h$. Use the first $u+1$ marks of the increasing greedy Sidon sequence starting at zero. Its $j$th mark is at most $3j^3$ for $j\ge1$. Indeed, any earlier skipped integer $x$ either has $2x$ among pair sums of the first $j$ accepted marks, or has $x+y$ there for some accepted $y$. These obstructions are monotone as the accepted set grows. The count therefore gives $a_j\le j+(j+1)\binom{j+1}{2}\le3j^3$. Large enough integers always pass the finite test.

Consequently $B\le3u^3$. At $k\le h$ the ratio is at most $3u/(h+1)$, since $2^k/(k+1)$ is nondecreasing. For the remaining ranks use (1) with $w=1$, $m=2B+3$ and $U\le N$. At $i=2^k\ge2u$ the mark is less than $12u^3+3+48Ni$. Dividing by $(k+1)i^2$ gives at most $(4u+24N/u)/(h+2)\le52u/(h+2)$. Now $u\le\sqrt N$ and $h+1\ge(H+1)/2$. Horizons zero and one follow directly from the marks $0,1,3$.

The unrestricted asymptotic bound is weaker than the one obtained by truncating Cilleruelo's explicit infinite sequence, which has counting function $x^{\sqrt2-1+o(1)}$. Inverting that relation gives $d_H\le2^{(\sqrt2-1+o(1))H}$. The uniform extension of a prescribed *growing* prefix, its simultaneous rank estimates, and its multiplicity are the distinct conclusions here. [Cilleruelo, *Infinite Sidon sequences*, Advances in Mathematics 255 (2014), 474–486](https://doi.org/10.1016/j.aim.2014.01.011)
