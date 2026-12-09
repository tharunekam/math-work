# Positive upper density of band-preserving exchanges in an infinite Sidon set

There is an infinite Sidon set of positive integers with endpoint code `b`, a fixed offset $1\le h\le64$, and arbitrarily large horizons $H$ such that at least $H/2048$ distinct starts $d\le H$ have the following properties. The labels $d,d+h$ and their exchanged labels $u,u+h$ all lie in $[1,H]$. Each of these four labels $v$ satisfies $v<b(v)<v^{3/2}$. The exchange at offset $h$ interchanges $d$ and $u\ne d$.

## Building the infinite set

For an odd prime $p$, take $r_i\in\{0,\ldots,p-1\}$ congruent to $i^2\pmod p$ and set $a_i=2pi+r_i$ for $0\le i<p$. These marks increase strictly and fit in $[0,H]$ for $H=2p^2$. If $a_j-a_i=a_l-a_k>0$, the difference between the two residue corrections has absolute value at most $2p-2$. The two multiples of $2p$ must therefore coincide. Thus $j-i=l-k=s$ with $0<s<p$. Reducing modulo $p$ gives $s(2i+s)=s(2k+s)\pmod p$. Since $p$ is odd, $i=k$ and $j=l$. Each positive difference occurs at most once.

At stage $j$, let $A$ be the finite existing prefix, $D$ its positive differences, and $W=\max(A\cup\{0\})$. Choose an integer $R_j\ge\max\{W,j^2(1+|D|)^2,j\}$. Choose $p$ so large that
$$
H\ge 2^{128},\qquad |D|+64\le p/10,\qquad
X:=\lceil H^{5/4}\rceil>R_j^{3/2},\qquad X-W>\max\{H,R_j\}.
$$
The horizons can increase strictly. For each realized difference in $D\cup[1,64]$, delete one endpoint of its unique pair in the new block. This costs at most $|D|+64$ marks. Translate the surviving block by $X$, leaving at least $9p/10$ marks in $[X,X+H]$.

Three checks establish that the enlarged set is Sidon.

1. Differences within the new block are unique and avoid every old–old difference by deletion.
2. Every new–old difference is at least $X-W>\max\{H,R_j\}$. It exceeds every new–new difference, which is at most $H$, and every old–old difference, which is at most $W\le R_j$.
3. Equality $y-x=y'-x'$ between two new–old differences implies $y-y'=x-x'$. If the pairs differ, their nonzero absolute differences occur both within the old prefix and within the new block, contrary to the first check.

Beginning with the empty set gives an infinite union with unique positive differences and no difference of length at most 64. Define $b(d)$ as the lower mark of the pair realizing $d$, with value zero for unrepresented labels and $b(0)=0$. A pair of distinct marks $x<y$ has $b(y-x)=x$, giving exactly the registered consistency premise.

## Counting exchanges

Fix a stage. The surviving block realizes at least $(9p/10)(8p/10)/2=9H/50$ distinct positive labels. Discard labels below $H/16$. The remaining set $S$ has size at least $9H/50-H/16>H/10$. For $d\in S$ the lower mark lies in $[X,X+H]$. Our size threshold gives $H<X\le X+H\le2H^{5/4}<(H/16)^{3/2}$, so $d<b(d)<d^{3/2}$.

Partition $[0,H]$ into bins of width 65. Every member of $S$ except the last in its bin begins an increasing pair in $S$ at distance $h\le64$. This gives at least $|S|-H/65-1$ such pairs. Write $x=b(d)$, $y=b(d+h)$. Equal lower marks would give two upper marks at distance $h$, and $0<|x-y|\le h$ would give a forbidden short difference. Hence $|x-y|>h$. If $x<y$, the exchanged start is $u=y-x$ with lower marks $b(u)=x$, $b(u+h)=x+d$. If $y<x$, it is $u=x-y-h$ with $b(u)=y+d+h$, $b(u+h)=y$. These identities follow from the four endpoints and applying the same exchange again returns $d$.

For fixed $h$, each fixed start has three marks with middle $m$, either $m-d,m,m+d+h$ or $m-d-h,m,m+d$. In a given orientation, two distinct starts sharing $m$ would repeat their positive separation among both the lower and the upper marks. Thus each $h$ allows at most $2p$ fixed starts. Across the 64 offsets the nonfixed count is at least
$$
H/10-H/65-1-128p\ \ge\ H/16.
$$
Indeed $128p/H=64/p\le1/1024$ and $1/H\le1/1024$.

All four endpoints of each exchange are in the same block. Hence $u,u+h\le H$ and the new lower marks are in $[X,X+H]$. For each offset the involution is injective, so at most $H^{7/8}$ starts have $u<H^{7/8}$. Discarding these costs at most $64H^{7/8}\le H/1024$. All remaining partners $v\in\{u,u+h\}$ satisfy $v<b(v)<v^{3/2}$, since $v\le H<X$ and $v^{3/2}\ge H^{21/16}>2H^{5/4}$. More than $H/32$ band-preserving nonfixed starts remain when summed over the offsets. One offset supplies at least $H/2048$ starts at this stage. The same offset does so along an infinite subsequence.

## Scope of the obstruction

At the intermediate horizons $R_j$, any gap $d\le R_j$ in the band must already come from the earlier prefix. A gap joining that prefix to any future mark exceeds $R_j$, and a gap between future marks has lower endpoint at least $X>R_j^{3/2}$. Thus at most $|D|$ band labels occur through $R_j$, and their lower density is zero. Likewise the integer endpoint sum at $R_j$ is at most $|D|\sqrt{R_j}\le R_j/j$. Every future-only lower endpoint exceeds $R_j$ and contributes zero.

This establishes compatibility of Sidon uniqueness with repeated positive upper density of two-element exchanges entirely inside the same band at one fixed offset. The constructed code has arbitrarily small normalized endpoint means and zero lower density in this band. An argument for the full H2 statement must use information beyond the stated upper-density recurrence.
