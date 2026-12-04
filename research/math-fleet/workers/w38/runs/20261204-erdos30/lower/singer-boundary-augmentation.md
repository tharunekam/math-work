# Extending a near-complete Singer ruler by a second block

## Exact placement test

For a finite integer set $A$, write $\Delta^+ A=\{a-a':a,a'\in A,\ a>a'\}$. Suppose $A$ and $B$ are nonempty Sidon sets, and $t+\min B>\max A$. Put $U=\Delta^+ A\cup\Delta^+ B$. The union $A\cup(t+B)$ is Sidon precisely under these two conditions:

$$\Delta^+A\cap\Delta^+B=\varnothing,\qquad t\notin U+A-B.$$

The positive differences comprise the internal differences in $U$ and the cross differences $t+B-A$. An internal difference from each block agrees precisely when their positive difference sets intersect. Two distinct cross pairs agree precisely when there is a nonzero signed difference shared by the blocks, equivalently a shared positive difference. A cross difference equals an internal one exactly at a forbidden shift in $U+A-B$. This test applies to any already chosen internal dilation or reflection of the auxiliary block. Feasible shifts in a prescribed interval are exactly its complement of forbidden shifts, provided the shared-difference test passes.

## A construction and its capacity near an intact Singer parent

Let $q$ be a prime power, $v=q^2+q+1$ and $n=q+1$. Take representatives $D\subseteq[0,v-1]$ of an affine Singer perfect difference set. Normalize $0\in D$. Then $D\cup\{v\}$ is an integer Sidon set of $q+2$ marks and span $v$. More generally, select any subset of the residues of $D$, choose one representative of each in $[0,2v-1]$, and optionally include the other lift of one residue. The resulting set is Sidon. For a positive difference nonzero modulo $v$, modular uniqueness fixes its ordered pair of endpoint residues. At most one of those two residues has two lifts. Changing that lift changes the integer difference by $v$, so an equality forces identical lifts. The only possible positive difference congruent to zero modulo $v$ is $v$, and at most one pair supplies it. Conversely two doubled residues supply the same positive difference $v$.

This one-mark construction is sharp for sufficiently large Singer parents in the relevant extension range, even when the original ruler may lose $o(q)$ marks. More precisely, take $0\le\Delta<v$, $t$ erased marks, and

$$J=[\lceil(v+\Delta)/2\rceil,v-1]\cap\mathbb Z,\quad C=4\sqrt q\left(1+\sum_{j=1}^{(v-1)/2}1/j\right)^2.$$

Assume $4t+C<n(|J|/v)^2$. If an integer Sidon set $A\subseteq[0,v+\Delta]$ contains at least $n-t$ of the original marks of $D$, then every member of $A$ reduces to a residue in $D$, and $|A|\le q+2$. This allows additions in original gaps as well as beyond the old endpoint. The set $D\cup\{v\}$ attains the bound under the stated normalization. For fixed $0\le c<1$ with $\Delta/v\to c$, the sufficient erasure condition includes $\limsup t/q<(1-c)^2/16$. In particular, any $\Delta=o(v)$ and $t=o(q)$ satisfy it eventually.

To prove this, let $y\in[0,v+\Delta]$ have residue $s\notin D$. If $y\ge v$, use the displayed $J$. For $x,z\in J$ one has $0\le w=x+z-y\le v-2$. If $0\le y<v$, use instead

$$J_y=[\lceil y/2\rceil,\lfloor(y+v-1)/2\rfloor]\cap\mathbb Z.$$

It is contained in $[0,v-1]$, it has at least $\lfloor v/2\rfloor\ge |J|$ points, and it gives $0\le x+z-y\le v-1$. The uniform Singer rectangle estimate in `singer-block-rigidity.md`, Section 6, gives at least $n(|J|/v)^2-C$ ordered triples $x,z,w\in D$ with $x,z$ in the chosen interval and $x+z-w\equiv s\pmod v$. The integer lift of $w$ established above makes each triple an actual equality $x+z=w+y$. Since $y$ has outsider residue, this is a nontrivial Sidon collision if all three old marks survive.

One erased mark destroys at most four ordered triples. With the first summand fixed, $z-w=s-x$ is a nonzero residue, so at most one ordered pair contributes. The same bound holds for the second summand. With $w$ fixed, modular Sidonicity leaves at most one unordered pair $\{x,z\}$, hence at most two orderings. This upper count includes repeated summands. The strict inequality in the hypothesis ensures a surviving collision for every possible outsider $y$. All surviving or added positions consequently lie among the two lifts of residues in $D$, giving the claimed cardinality bound.

The analytic input is the previously reviewed uniform rectangle estimate for affine Singer sets, including its diagonal-polarity case. The unconditional positive construction uses only modular Sidonicity. The upper bound concerns parents retaining at least $n-t$ original marks inside this two-period band. A constructive interpolation gaining a growing number of marks would need a different family or a reconstruction moving enough old marks to escape the persistence assumption. The exact full lower bound remains open.
