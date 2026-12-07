# The exact graft criterion is ordinary packing of one finite residue set

Fix $F,h,C,S_k$ as in [the exact rounded-graft theorem](ExactUniversalRoundedGraft.md). Write $S=\bigcup_k S_k=C+(h-1)(F\cup\{C\})$. The following description eliminates the nonzero donor discrepancy from the test.

For a reduced rational slope $p/q\ge1$ form the finite set of integers
$$W_q=\bigcup_{k=1}^h\ \bigcup_{s\in S_k}\{qs-k(q-1),\ldots,qs\}.$$
Then the slope works for every $B_h$ donor **if and only if reduction $W_q\to\mathbb Z/p\mathbb Z$ is injective**. The integers in the union are deduplicated before taking residues. For an irrational slope $\lambda\ge1$, put $W=\bigcup_{k,s}(s-k,s]$. The slope is universally safe if and only if the sets $W+\lambda j$, $j\in\mathbb Z$, have pairwise disjoint interiors.

Indeed the rational obstruction for $(k,l,s,t,z)$ means exactly that $p z$ is the difference of integers in the two displayed intervals, with $z\ne0$. The irrational strict obstruction means the interiors of the corresponding intervals overlap after translation by $\lambda z$. Since all endpoints of $W$ are integers, the interval-union statement agrees with the strict constituent tests. Nonempty open intersections cannot consist only of finitely many constituent endpoints. For integer slopes $q=1$, $W_1=S$: a modulus $p$ works for every donor precisely when $F\cup\{C\}$ is a modular $B_{h-1}$ set modulo $p$ (including injectivity of the original site labels).

## Volume and endpoint corrections

Let $A=|W|$ be the ordinary real length of $W$. Every irrational safe slope satisfies $\lambda\ge A$ by periodic packing. Every reduced rational safe slope satisfies $p\ge|W_q|$. For every denominator,
$$q A-\sum_{k=1}^h(k-1)|S_k|\le |W_q|\le q A,\qquad |W_q|\ge q|S|.$$
The integer points in $qW$ number exactly $qA$ because all constituent intervals have integral endpoints and are half-open. On each label interval, replacing the integer points of $qW$ by the corresponding block in $W_q$ deletes its $k-1$ leftmost points. For the last bound, each label $s$ supplies the full block $\{qs-(q-1),\ldots,qs\}$ and these blocks are pairwise disjoint for different integer $s$.

There is an exact formula for $q\ge\max(1,h-1)$. In each ordered $S_k$ let $c_k$ be one plus the number of consecutive gaps $\ge k$. Then
$$|W_q|=q A-\sum_{k=1}^h(k-1)c_k.$$
Different count classes are physically separated by more than $h$ before scaling. Within a class, adding the next label, at physical gap $d$, contributes $\min(qd,kq-k+1)$ lattice sites beyond the existing union. For $q\ge k-1$ this is $qd$ when $d<k$, and $kq-k+1$ when $d\ge k$. The initial class interval contributes $kq-k+1$. The same recurrence with lengths scaled by $q$ for the continuous union proves the formula. In particular any sequence of safe rationals whose denominators tend to infinity has limiting inferior slope at least $A$. At $h=2$, $F=\{0,1\}$, $C=6$, one has $A=4$ and $|W_2|=7$. The optimal rational slope $7/2$ compresses the normalized residue set bijectively onto $\mathbb Z/7\mathbb Z$.

## A stronger necessary bound in every order

Put $E=F\cup\{C\}$, of size $n=m+1$, and $k=h-1$. All distinct physical $k$-sums of $E$ must be separated by at least 1 on the circle of circumference $\lambda$. For irrational slopes this follows from the unit subintervals in the periodic packing. For rational slopes, two such distinct sums differ by an integer $d\ne0$. If $|d-\lambda z|<1$ for a nonzero $z$, the two corresponding blocks of $q$ consecutive lattice sites in $W_q$ intersect modulo $p$, contradicting injectivity. A zero multiple cannot yield strict distance below one for nonzero $d$.

For any $a,b\ge0$ with $a+b=k$, distinct elements of $aE-bE$ are consequently 1-separated on the same circle: subtracting two signed records gives a difference of two $k$-sums. Thus
$$\lambda\ge |aE-bE|.$$
To count exactly, cancel common summands from each record. Each resulting signed index vector is identified by its positive and negative multiplicities. Two different vectors cannot have the same integer value, since their equal value would give a forbidden equality of $k$-sums in $E$. The attainable vectors of total coefficient $a-b$ have positive mass $a-j$ and negative mass $b-j$ for some $0\le j\le\min(a,b)$, on disjoint supports. They can all be padded back to sizes $a,b$. Hence their number depends only on $a,b,n$. Its leading term for fixed $a,b$ is $n^{k}/(a!b!)$, from all-distinct, mutually disjoint sites. The balanced choice $|a-b|\le1$ improves the leading constant of the ordinary $|kE|$ spacing bound by $\binom{k}{\lfloor k/2\rfloor}$. In order three this gives the explicit uniform lower bound
$$\lambda\ge n(n-1)+1=m(m+1)+1,$$
by using each signed difference between distinct sites and 0. The bound concerns all safe real slopes. It is independent of the larger worst-case obstruction for certain seeds.

For a singleton $F=\{t\}$ the exact optimal universal dilation in every order is $h$. Here $C-t=h t+h+1\equiv1\bmod h$, and the $h$ tags $ht+k(C-t)$ are all distinct modulo $h$. This proves sufficiency at the integer slope $h$; the $h$ labels in $S$ give the matching lower bound.
