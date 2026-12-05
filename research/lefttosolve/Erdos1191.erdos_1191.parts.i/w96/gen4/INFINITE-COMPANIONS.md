# An undilated Sidon subset with infinitely many prescribed companions

Let $S$ be an infinite Sidon set in the natural numbers, and let $F$ be a finite Sidon set. Let $U_1,U_2,\ldots$ be any finite or countable nonempty family of infinite subsets of the natural numbers. The sets $U_j$ may overlap each other, $F$, or $S$. For any $0<\beta<1/3$ there are disjoint sets $G\subseteq S$ and $C\supseteq F$ such that

- $W=C\cup G$ is Sidon and its first $|F|$ marks are exactly $F$;
- $C$ contains infinitely many selected marks from each $U_j$;
- $G(x)/S(x)\to\beta$ and $W(x)/S(x)\to\beta$, where $H(x)=|H\cap[1,\lfloor x\rfloor]|$.

In particular $L(W)=\beta L(S)$ for the critical lower limit of Erdős 1191(i). The selected companion marks can be arbitrarily sparse. The theorem prescribes membership in every $U_j$ infinitely often, without imposing a growth rate for that subsequence.

There is a simultaneous strengthening. Given any countable list of infinite subsets $S_1,S_2,\ldots$ of $S$, the same construction satisfies
$$
\frac{(G\cap S_i)(x)}{S_i(x)}\to\beta,
\qquad
\frac{(W\cap S_i)(x)}{S_i(x)}\to\beta
$$
for every $i$. No disjointness of these test subsets is needed.

## Choosing the rotation and the companions

Include $S$ itself among the test sets. Put $B=\max(F\cup\{0\})$ and $\delta=(1/3-\beta)/2$. Choose $0<\alpha<\delta/(B+1)$ for which the positive elements of every $S_i$ and every $U_j$, in increasing order, are uniformly distributed after multiplication by $\alpha$ modulo one. Each input sequence excludes only a null set of multipliers by the [metric Weyl argument](METRIC-WEYL-THINNING.md). A countable union of those exceptional sets still has measure zero. In particular $\{\alpha f\}\in[0,\delta)$ for every $f\in F$.

The initial tail pool $T$ consists of all $s\in S$ above $2B$ with $\{\alpha s\}\in I=(1/3+\delta,2/3-\delta)$. For each $S_i$, it selects a relative fraction tending to $|I|=\beta$. The finite cutoff excludes zero regardless of whether zero belongs to $S$.

Fix a schedule $j(n)$ visiting every $U_j$ infinitely often. Recursively choose $c_n\in U_{j(n)}$ for $n\ge1$ such that $0<\{\alpha c_n\}<\delta$, $c_n>4\max(B,c_1,\ldots,c_{n-1},1)$, and
$$
S_i(c_n/4)\ge n^3\qquad (i\le n).
$$
For a finite list test all indices $i\le n$ that exist. At each stage the counting requirements hold beyond one finite threshold. Equidistribution along the scheduled infinite set supplies eligible marks beyond any threshold. Every selection is larger than the preceding marks, so overlaps in the prescribed sets cause no problem.

Let $C=F\cup\{c_1,c_2,\ldots\}$. Each $c_n$ exceeds twice the preceding maximum. An unordered sum using it once lies above all preceding sums, its double lies above all sums using it once, and cancellation distinguishes two sums using it once. Induction gives that $C$ is Sidon. The residues of $C$ and $T$ lie in disjoint arcs, so the sets themselves are disjoint.

## Removing witnesses of the two remaining collision types

Use the original pool $T$ throughout these deletion rules so that all witnesses are defined consistently.

1. For each positive difference $d$ of two marks of $C$, look for $t<u$ in $T$ with $u-t=d$. There is at most one such ordered pair by Sidon uniqueness. If it exists, delete $u$.
2. For each unordered pair of marks $c,c'$ of $C$, allowing $c=c'$, look for $t\le u$ in $T$ with $t+u=c+c'$. The unordered representing pair in $T$ is unique if it exists. Delete its larger mark $u$, also when $t=u$.

Let $D$ be the union of these deleted upper endpoints and $G=T\setminus D$. Write $N(y)=|\{n:c_n\le y\}|$. If the first rule deletes a mark $u\le x$ for a difference involving $c_n$ as its larger companion, then $u\ge d>3c_n/4$, so $c_n<2x$. If the second rule deletes $u\le x$, then $c+c'=t+u\le2x$, hence both nonnegative companions are at most $2x$. Pairs entirely inside $F$ can be counted without restricting $x$. Consequently, with $m=|F|+N(2x)$,
$$
D(x)\le \binom{m}{2}+\binom{m+1}{2}=m^2 .
$$
This argument also covers sums involving a prescribed zero. Both the difference and sum rules allow multiple pairs to designate the same upper endpoint.

For each fixed $i$ put $n=N(2x)$. As $x\to\infty$ we have $n\to\infty$; eventually $n\ge i$ and $c_n/4\le x$. Then $S_i(x)\ge n^3$, so $D(x)/S_i(x)\to0$. Also $C(x)/S_i(x)\to0$. Thus finite initial trimming, the two deletion rules, and adding the companions leave the specified relative limits unchanged. More generally, given any positive budget $b(x)\to\infty$, one may impose $b(y)\ge n^3$ for all $y\ge c_n/4$ when choosing $c_n$. This additionally gives $D(x)+C(x)=o(b(x))$.

Finally the sums within $C$ and within $G$ satisfy Sidon uniqueness. The second deletion rule separates a $C+C$ sum from a $G+G$ sum. Equal mixed sums $c+t=c'+t'$ have equal terms unless there is a positive common difference of $C$ and $G$, which the first rule excludes. The fractional parts of $\alpha(C+C)$ lie in $[0,2\delta)$, those of $\alpha(C+G)$ in $(1/3+\delta,2/3)$, and those of $\alpha(G+G)$ in $(2/3+2\delta,1)\cup[0,1/3-2\delta)$. The mixed range is disjoint from both same-type ranges. This verifies all unordered pairs, including doubles. All added marks exceed $B$; the prescribed initial segment and every scheduled infinite companion subsequence survive.
