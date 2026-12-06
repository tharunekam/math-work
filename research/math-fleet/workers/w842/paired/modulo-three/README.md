# An explicit construction for distinct residues modulo three

For integers $c>m\ge3$ with $c\not\equiv m\pmod3$, there is an exact $c$-edge-coloring of the countably infinite complete graph that avoids the palette size $m$ on every infinite induced complete subgraph. The construction gives uniform parameters for $c\ge127$ and a reproducible finite certificate for smaller totals.

Stacey and Weidl studied congruence classes modulo six. Ranđelović describes that prior coverage in the introduction and gives the cyclic-window construction in Section 4. We have not compared the complete 1999 congruence table with this formulation. This note provides explicit colorings, thresholds and replay evidence without asserting priority for a residue class. The small homogeneous certificates use the templates credited to @ordinarybob. [Stacey and Weidl (1999)](https://doi.org/10.1006/jctb.1998.1855). [Ranđelović, arXiv:2512.04233](https://arxiv.org/pdf/2512.04233).

## Paired opposite edges of a four-set

Choose four groups of $q$ anchors for an odd positive integer $q$. Other anchors, if present, need no group-specific modification. For each ordered pair $(a,b)$ of residues modulo $q$, take the four anchors with coordinates
$$
a,\qquad b,\qquad a+b,\qquad a+2b
$$
in the four respective groups. Two of these blocks have at most one common anchor. Any two assigned coordinates recover $a,b$: the determinants of the corresponding two rows have absolute value 1 or 2, both invertible modulo odd $q$. For $q=1$ the sole block is immediate.

Start with different colors on all finite anchor pairs. On each retained block identify its opposite edges in each of the three perfect matchings, using three separate colors unique to that block. Because blocks share at most one anchor, their edge sets are disjoint. A selected subset of $s$ anchors containing $E$ whole retained blocks has exactly
$$
T(s)-3E,\qquad T(s)=s(s-1)/2
$$
internal colors. Each color pair contributes a loss precisely when all four of its block's vertices are present. Every such palette is 0 or 1 modulo three.

Every integer $w\ge124$ with $w\not\equiv2\pmod3$ is realizable as the full internal palette. Choose the least $n$ with $T(n)\ge w$ and $T(n)\equiv w\pmod3$. Eligible indices are at most three apart because triangular residues repeat $0,0,1$ as $n$ moves through the three residue classes. Therefore $T(n)-w<3n-6$ for the orders in question. Take the largest odd $q\le n/4$. For $20\le n\le35$, direct inspection gives $q^2\ge n-2$. For $n\ge36$, the same inequality follows from $q\ge n/4-2$. Retain exactly $(T(n)-w)/3$ blocks. For the small remaining candidate orders the driver checks $124\le w\le171$ directly. The largest missing nonnegative internal total of residue 0 or 1 in this particular small-order enumeration is 123.

## Attaching the infinite tail

For $m\equiv0\pmod3$, color every tail-tail and anchor-to-tail edge with one fresh color. For $m\equiv1\pmod3$, give those two types of edges two distinct fresh colors. Write $h=1$ or $2$, respectively. With at least one anchor, the external contribution is $h$, while $m-h\equiv2\pmod3$. Choose the full internal count $w=c-h$. The hypotheses $c\ge127$ and $c\not\equiv m\pmod3$ give $w\ge124$ and $w\not\equiv2\pmod3$.

For $m\equiv2\pmod3$, put the first two block groups in $A$ and the last two in $B$, assigning unused anchors arbitrarily to either part. Give tail-tail, $A$-to-tail and $B$-to-tail edges three distinct fresh colors. Both parts are nonempty. An infinite subset meeting both has three external colors, so its internal count cannot be $m-3\equiv2\pmod3$. Its full prescribed internal count is $c-3$. A subset meeting just one part contains no whole retained block, and its palette is $2+T(s)$. Thus only $m=T(k)+2$ requires a different coloring. Subsets wholly inside the tail have just one color throughout.

## The triangular exceptional form

Suppose $m=T(k)+2$ in the preceding case. Choose the least $n$ with $T(n)\ge c-1$. Then $d=T(n)-(c-1)\le n-2$, and $n\ge7$ since $c\ge127$. Arrange the anchors on a cycle. Mark any $d$ distinct runs $(i,i+1,i+2,i+3)$, with indices modulo $n$. For every marked run identify the edges $(i,i+3)$ and $(i+1,i+2)$, giving each pair its own color. The first edges have cyclic length three and the second length one. For $n\ge7$ all designated edges are distinct. All other internal edges have individual colors and all tail edges share one additional color.

The total is $c$. A proper set of $s$ anchors contains at most $\max(0,s-3)$ cyclic runs of length four. Partitioning the set into its contiguous runs gives this inequality. For $s\le k$ the internal palette is at most $T(k)<m-1$. A proper subset with $s=k+1$ has at least $T(k+1)-(k-2)=T(k)+2>m-1$ internal colors. A full subset at this size uses $c>m$ after adding the tail. Every larger subset contains one of the preceding size.

## Finite certificate

For all $3\le m<c\le126$ with differing residues, deterministic search recovers 5,045 two-class, 79 singleton-marker and one doubleton-marker coloring. A literal verifier checks all 5,125 prescribed totals and exclusions by enumerating each class-size prefix. It counts 967,588 finite edges and 419,060 induced palettes. The maximum witness order is 121. The ordered witness digest is `5bf06d095d8cd2db9010ff2aa6a9cfc57ce55dd7a0b04238e5d5d5976fc01d24`.

Run `node verify.mjs` here to reproduce the small certificates and verify the finite parameter checks, 12,336 literal block subsets and 8,058 proper cycle subsets. The exported `prescribedLarge(m,c)` returns the anchor order, background convention and retained-block count, or the cyclic-window parameters.
