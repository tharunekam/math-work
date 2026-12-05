# Small inverse-stable farthest layers force short simultaneous conjugators

All statements below use the original signed group $G_n=\mathrm{SL}_2(\mathbb Z/n)$, its four registered generators, and its right word metric. Put $\phi=(1+\sqrt5)/2$, let $J=\mathrm{diag}(1,-1)$ as a matrix over $\mathbb Z/n$, and set
$$
 E_n=\{aI:a^2=1\}\ \cup\ \{aJ:a^2=-1\}.
$$
All these matrices belong to $G_n$; conjugation by each permutes its four moves.

**Localization.** Let $A=A^{-1}\subset G_n$ have metric diameter $r$. Suppose $A$ contains an internal edge of rotation type and an internal edge of translation type, at possibly different places. If $2\phi^{4r}+2<n$, every $x\in A$ is within word distance $4r+3$ of $E_n$.

Fix $x\in A$. For every $y\in A$, inversion-stability gives $|yx^{-1}|=|xy^{-1}|=d(x^{-1},y^{-1})\le r$. If $y,ya\in A$ then
$$
 xax^{-1}=(yx^{-1})^{-1}(yax^{-1})
$$
has length at most $2r$. Orient the two edges with $a=S,T$, respectively. Lift these two short conjugates to $U,V\in\mathrm{SL}_2(\mathbb Z)$, each by an integral word of length at most $2r$. The Euclidean operator norms of $S^{\pm1}$ are one and those of $T^{\pm1}$ are $\phi$. Therefore the integral traces of $U,V,UV$ have absolute values at most $2\phi^{4r}$. The respective residues are $0,2,1$ since the three matrices are congruent to conjugates of $S,T,ST$. The size hypothesis forces
$$
 \operatorname{tr}U=0,\quad\operatorname{tr}V=2,\quad\operatorname{tr}(UV)=1 .
$$

These trace equations classify the pair over the integers. The unipotent $V$ is nonidentity (otherwise the last trace is zero). Complete a primitive integral eigenvector of $V$ to an oriented basis $P\in\mathrm{SL}_2(\mathbb Z)$. In this basis $V'=T^m$, $m\ne0$, and $U'=\left(\begin{smallmatrix}a&b\\c&-a\end{smallmatrix}\right)$. The mixed trace gives $mc=1$. If $m=c=1$ then $U'=T^aST^{-a}$. If $m=c=-1$ then $U'=T^{-a}(-S)T^a$. Thus there are $Z\in\mathrm{SL}_2(\mathbb Z)$ and $\epsilon=0$ or $1$ such that $Y=ZJ^\epsilon$ simultaneously conjugates the integral pair $(S,T)$ to $(U,V)$.

Reducing modulo $n$, the matrix $Y^{-1}x$ centralizes both $S$ and $T$. Over any ring $\mathbb Z/n$, commuting with $T$ forces the lower-left entry to vanish and both diagonal entries to agree; commuting with $S$ then forces the upper-right entry to vanish. Hence $x=Z e$ with $e\in E_n$, since $\det x=1$. To bound the word length of $Z$ independently of the choice of eigenvector, work in $\mathrm{PSL}_2(\mathbb Z)=\langle s\rangle *\langle b\rangle$, where $b=st$ has order three. In this free product the reduced representative of a conjugate of $s$ is $u s u^{-1}$; the centralizer of $s$ is $\langle s\rangle$. The projective class of $Z$ conjugates $s$ to $[U]$ in both cases. Each signed $s,t$ letter costs at most two free-product letters and vice versa. Since $|U|_{S,T}\le2r$, its reduced free-product length is at most $4r$, and $u$ has at most $(4r-1)/2$ syllables. The class of $Z$ is $u$ or $us$ and has registered projective length at most $4r+1$. Choosing the correct signed lift costs at most two additional rotations. Since $e^{-1}Ze$ has the same length as $Z$ modulo $n$, this proves the assertion.

**Application to the final signed comparison.** Write $D=\operatorname{diam}G_n$, $A=L_D$, and $r=\operatorname{diam}L_D$ in the ambient graph. Inversion preserves distance to the identity. If $|L_D|>|L_{D-1}|$, then both internal edge types must occur in $A$. In fact if a given type never occurs, right multiplication by its positive generator injects $L_D$ into $L_{D-1}$. The localization therefore applies to every element of any small-diameter last-layer rebound.

For an odd prime power $n=p^a$ with $p\equiv3\bmod 4$, $E_n=\{I,-I\}$. The polynomial $X^2+1$ has no root already modulo $p$; the only square roots of one modulo an odd prime power are $\pm1$. Since the word length of $-I$ is at most two, a last-layer rebound forces
$$
      2\phi^{4r}+2\ge n\qquad\hbox{or}\qquad D\le4r+5 .
$$
In particular its farthest set must have ambient diameter $\Omega(\log n)$ on this infinite family. Here $D\gg\log n$ follows just by counting words in a bounded-degree graph of size $n^3(1-p^{-2})$. For a connected farthest set a rebound consequently forces cardinality $\Omega(\log n)$ too. Disconnected small-cardinality farthest sets can have large ambient diameter, and this argument retains that distinction. No global unimodality claim is used.

This restricts odd principal-level terminal behavior through the inversion symmetry of the *whole* farthest sphere, which is stronger than only inspecting the local cubic or signed neighbor pattern of one component.
