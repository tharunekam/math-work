# Adjoining a prescribed prefix by retaining original marks

Let $A$ be an infinite Sidon set of natural numbers, let $F$ be any finite Sidon set, and write $m=|F|$. There is an infinite $G\subseteq A$ such that $F$ is the initial segment of $F\cup G$, the union is Sidon, and for some finite constant $c$ and every cutoff $x$,
$$
(m+1)|G\cap[1,x]|\ge |A\cap[1,x]|-c.
$$
In particular the critical lower limit of the union is at least $1/(m+1)$ times that of $A$. The construction keeps the integer values of all retained marks. The coefficient depends only on the size of the requested prefix. This is a different conclusion from the uniform dilation construction.

## The conflict graph

Put $B=\max(F\cup\{0\})$. Since $A$ is Sidon, each positive difference through $B$ occurs at most once. Discard an initial segment of $A$ containing endpoints of all such pairs and all marks through $2B$. Let $T$ be the remaining infinite tail. Define a simple graph on $T$ as follows. For each $f\in F$ and $u,v,w\in T$ with $u\le v$ and $u+v=w+f$, include the edge $\{u,v\}$ when $u<v$, and include $\{u,w\}$ when $u=v$. In every case $w>v$ since $u>f$.

For a fixed $f$ a given vertex $a$ can be an input summand in at most one such relation: if $a+b=w+f$ then $w-b=a-f>0$, and Sidon uniqueness determines the ordered pair $(w,b)$. For each relation in which $a$ is an input, it is incident to at most one new edge. An edge to a larger vertex can arise only when $a$ is an input. If $a$ is the target of a doubled input, its neighbor is strictly smaller. Hence $a$ has at most one larger neighbor per $f$ and at most $m$ larger neighbors in total.

## Simultaneous prefix estimates

Scan the tail in increasing order. Retain a mark unless an earlier retained mark is adjacent to it. In any prefix of this enumeration, each rejected mark is adjacent to a retained mark in that same prefix. A retained mark accounts for itself and at most $m$ later rejected neighbors. Consequently the retained marks $G$ satisfy
$$
(m+1)|G\cap[1,x]|\ge |T\cap[1,x]|
$$
at every $x$. The same infinite greedy choice works for all cutoffs. This proves the claimed inequality with $c=|A\setminus T|$.

Old–old sums lie at most at $2B$, below every sum involving a tail mark. Two equal mixed sums must have the same tail mark because distinct tail marks are more than $B$ apart. Their old summands then agree. Equality of a mixed sum and a tail–tail sum would realize one of the excluded graph edges, including in the doubled case. The remaining equalities are covered by the Sidon property within each set. Thus $F\cup G$ is Sidon. Multiplication of the counting inequality by $\sqrt{\log x/x}$ and passage to the lower limit gives the stated critical bound, since $c\sqrt{\log x/x}\to0$.

The result applies to subsets of an arbitrary given Sidon sequence, including candidates with positive critical lower density if any exist. It does not decide whether any such candidate exists.
