# A bounded inverse-stable deficient set in the genuine odd signed levels

For every sufficiently large odd modulus $n$, the signed four-generator Cayley graph of $\mathrm{SL}_2(\mathbb Z/n)$ contains a set $F_n$ with the following properties.

* $|F_n|=578$ and its exterior vertex boundary has size 510.
* Inversion and the root-preserving reflection $x\mapsto JxJ$, $J=\mathrm{diag}(1,-1)$, both preserve $F_n$.
* Every vertex of $F_n$ is at word distance at least $\log_\phi((n-1)/128^2)-16$ from the identity, where $\phi=(1+\sqrt5)/2$.
* Every vertex in each of the first ten multi-source distance layers starting with $F_n$ can move out one layer at a time through distance ten.

Thus inverse symmetry of the entire set, rooted reflection symmetry, remoteness, and ten layers of predecessor availability are jointly insufficient as a local proof of the final sphere comparison. The sets are explicitly constructed subsets of the original graphs. Their vertices are not asserted to share one distance to the identity. Their disconnected geometry is compatible with the separately proved signed inverse-stable localization theorem.

Work initially in the projective group. Let $P$ be the 17-vertex path of the palindromic word in verify.py, translated so its middle vertex is 1. Its vertices are within distance 8 of 1, their four entries have absolute value at most 3, its exterior boundary has size 15, and reflection by $J$ preserves $P$. Put $t=128$ and, over the rationals or modulo any odd $n$, set
$$
 g=\begin{pmatrix}0&-t^2\\t^{-2}&0\end{pmatrix},\qquad A=P^{-1}gP.
$$
We have $g^{-1}=-g$ and $JgJ=-g$. In the projective group $A$ is therefore invariant under inversion and rooted reflection.

The 17 left translates $p^{-1}gP$ have disjoint closed ten-neighborhoods for $n>20t^8$. To see this, a meeting would join the two centers $p^{-1}g,q^{-1}g$ by a word of length at most $2(8+10)=36$. Put $X=pq^{-1}=(a,b;c,d)$. Its integral determinant is one, its entries have magnitude at most 18, and $p\ne q$ rules out $X=\pm I$. The relative displacement of the centers is
$$
 g^{-1}Xg=\begin{pmatrix} d&-ct^4\\-b/t^4&a\end{pmatrix}.
$$
If $b\ne0$ this is nonintegral. If $b=0$ then $c\ne0$, since $\pm I$ are the only integral diagonal matrices of determinant one. In that case the upper-right entry has absolute value at least $t^4>\phi^{36}$, exceeding the norm bound for a length-36 word. Hence no such integral word represents this displacement over the rationals. After clearing denominators by $t^4$, every entry of the difference with either sign of an integral word of length at most 36 has magnitude at most $18t^8+t^4\phi^{36}<20t^8$. Congruence cannot create an equality for any larger odd modulus. Each individual ten-neighborhood embeds unchanged because it is a left translate of a subset of the integral ball of radius 18, where all entries are bounded by $\phi^{18}$. For the distance-ten successor test only paths inside the closed ten-neighborhood are needed.

Consequently $A$ has $17^2=289$ vertices and $17\cdot15=255$ exterior vertices. Its full inverse image $F_n$ in the original signed group has twice each size, since every projective generator edge lifts and every signed generator projects to a projective generator. Distance to the full preimage of a set equals projective distance to that set, so the verified ten-layer property lifts too. Finally a signed lift of either sign of $g$ has a lower-left entry $c$ with $t^2 c\equiv\pm1\bmod n$. Since $t^2 c\ne\pm1$ as integers, $|c|\ge(n-1)/t^2$. The operator norm bound for integral signed words gives the distance lower bound for $g$; the two path translates cost at most sixteen letters.

The generic diagonal rational parameter used to separate the clusters has now been specialized to the fixed power of two above. All odd moduli are admissible; no primality or genericity hypothesis is implicit.
