# Appendable cubic blocks with robust local saturation

For all sufficiently large primes $q$, there is a set $B_q$ of $q$ nonnegative integers, a consecutive interval $W_q$ of length $19^3q^3$ containing $B_q$, and an explicit exceptional list $E_q\subset W_q$ of size $19^3q$ containing $B_q$ with the following properties.

* $B_q$ is $B_3$ allowing repetitions. Different vertices are more than $q^2$ apart. Different unordered two-sums, including doubles, are more than $q$ apart.
* Every $y\in W_q\setminus E_q$ has at least $\kappa q$ pairwise vertex-disjoint five-element subsets furnishing $y+b_1+b_2=b_3+b_4+b_5$. All six entries are distinct. One can take $\kappa=1/(200\cdot6^{15})$ for all sufficiently large $q$.
* After deleting fewer than $\kappa q$ arbitrarily chosen old vertices, every such $y$ remains blocked even for the six-distinct condition.

The same lift meets both separation and saturation. The exceptional list gives an upper bound on genuinely addable sites.

## Pair shifts on the moment curve

Let $V=\{v(x)=(x,x^2,x^3):x\in\mathbb F_q\}$ for $q>3$ prime. Newton's identities identify unordered triples with multiplicity from their first three power sums, and pairs from their first two. For $h=(2A,2B,2C)\ne0$ let $r(h)$ count ordered rows $(P,Q)$ of unordered vertex pairs, including doubles, with $\sum P-\sum Q=h$.

The parameter midpoint of $Q=\{v(x),v(y)\}$ is $s=(x+y)/2$, and its squared half-gap is $z=((x-y)/2)^2$. Half its vector sum is $(s,s^2+z,s^3+3sz)$. Each $(s,z)$ with $z$ a square, including zero, gives exactly one unordered pair. The midpoint of $P$ is $s+A$ and its squared half-gap $w$ must satisfy $w=z+B-2As-A^2$.

If $A\ne0$, put $m=B/(2A)$, $t=s-m$ and $\Delta=C/(3A)-A^2/3-m^2$. The third-coordinate equation, after substituting for $w$, gives exactly
\[
 z=(t+A)^2+\Delta,\qquad w=t^2+\Delta.
\]
Thus $r(h)$ counts the parameters where both values are squares. The condition $\Delta=0$ gives $h=v(m+A)-v(m-A)$ and $r(h)=q$; every nonzero old single difference arises this way. If $A=0$ and $B\ne0$, then $s=C/(3B)$ and $w=z+B$. The quadratic character $\chi$ with $\chi(0)=0$ gives
\[
                   4r(h)=q+1+\chi(B)+\chi(-B).
\]
Indeed the two linear character sums vanish, their product sum equals $-1$, and the two root corrections are $1+\chi(\pm B)$. If $A=B=0$ and $C\ne0$, then $r(h)=0$.

For $A\Delta\ne0$ the monic quadratics $f=t^2+\Delta$ and $g=(t+A)^2+\Delta$ are separable and have at most one common geometric root because $g-f=2At+A^2$. In the expansion of $4r$ using $2\,1_{\rm square}(u)=1+\chi(u)+1_{u=0}$, each single quadratic character sum is $-1$. The total extra root correction lies between zero and eight. At a simple zero of one polynomial the correction is at most two, and at a common zero it is three against the budget of four for two incidences. If $fg$ is squarefree, the smooth projective model of $Y^2=fg$ has genus one and two rational points at infinity, and therefore $|1+\sum_t\chi(fg)|\le2\sqrt q$ by Hasse's theorem. For a common root its linear factor is rational, and cancelling the square leaves a monic separable quadratic with sum $-1$, up to its omitted evaluation at the common root. Thus for all nonvertical shifts that are not old differences,
\[
                 q-3-2\sqrt q\le4r(h)\le q+5+2\sqrt q. \tag{1}
\]
For Hasse's theorem see [Silverman, The Arithmetic of Elliptic Curves, V.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf).

## Disjoint modular witnesses

Fix $X\notin V$. For a distinguished $v\in V$ take $h=X-v$. At most one $v$ gives a vertical $h$ by the first coordinate. At most two $v$ give an old single difference. Indeed $X=v+v'-u$ would be a proper signed representation, and $B_3$ forces equality of the negative vertices and then of the two positive pairs between any two such representations. For each remaining $v$ equation (1) gives at least $L=(q-3-2\sqrt q)/4$ rows furnishing $X+\sum Q=v+\sum P$.

Distinct rows for the same such $h$ have disjoint positive-pair supports, and likewise disjoint negative-pair supports. If $P_1=\{c,a\}$ and $P_2=\{c,b\}$ meet, then $a+\sum Q_2=b+\sum Q_1$. If $a=b$ pair uniqueness identifies the rows. Otherwise $B_3$ implies $a\in Q_1$ and $b\in Q_2$, so $h$ is an old single difference. Reverse signs for the other orientation. Within a row the pairs are disjoint, since an intersection would again give an old difference. At most four rows have a repeated entry within one pair by the quadratic zero tests (two linear tests in the $A=0$ case). At most two rows meet the distinguished vertex.

After deleting $d$ vertices, choose $v$ outside the deletions and the three exceptional choices. At most $2d$ rows for this $v$ meet a deletion. A five-distinct-old-vertex witness survives if $q-d>3$ and $L>2d+6$. Iteratively deleting all five used vertices produces at least $\lfloor(L-6)/10\rfloor=q/40-O(\sqrt q)$ pairwise disjoint witnesses for this fixed $X$.

## Integer digits and coverage

Use $M=19q$. For each $x$ and $1\le j\le3$, take the representative $e_j(x)\in[0,q)$ of $x^j$ and independent uniform sheets $s_j(x)\in\{0,1,2,3,4,5\}$. Set $D_j=e_j+qs_j$ and
\[
 b(x)=D_1(x)M^2+D_2(x)M+D_3(x).
\]
Every triple digit sum is below $M$, so ordinary triple equality implies vector equality and hence equality of the multisets. The first digits differ for distinct $x$, which gives a gap of at least $M^2-6qM-6q>q^2$. Distinct unordered pairs cannot have equal high and middle digit sums, by uniqueness of the first two power sums modulo $q$. If the high sum differs, their gap is at least $M^2-12qM-12q$. If only the middle sum differs, it is at least $M-12q$. Both exceed $q$.

Let $I=[-8q,11q)\cap\mathbb Z$. The numbers with base-$M$ digits in $I$ form the consecutive interval
\[
 W_q=[-8q(M^2+M+1),\,-8q(M^2+M+1)+M^3)\cap\mathbb Z.
\]
The three digits are unique by translating each by $8q$. All vertices belong to the interval. Exactly $19^3q$ integers in it have a three-digit residue vector in $V$, since every residue occurs 19 times in each coordinate. These are $E_q$.

For fixed $y$ off the list use the disjoint five-vertex witnesses of its residue vector. In one coordinate their canonical signed three-minus-two sum is $e+qJ_0$ with $0\le e<q$, $-2\le J_0\le2$. The target digit quotient $J$ lies between $-8$ and $10$, so $J-J_0$ is in $[-10,15]$. Every integer there is a sum of three sheets in $[0,5]$ minus two sheets in $[0,5]$. The success probability for this coordinate is therefore at least $6^{-5}$, and the success probability for the actual ordinary witness is at least $p=6^{-15}$. For this fixed target distinct matched witnesses use disjoint independent variables. Their number $m$ is at least $q/50$ for large $q$. The Chernoff lower-tail bound gives probability at most $\exp(-mp/8)$ of fewer than $mp/2$ successes (the individual probabilities may differ). The union bound over $M^3$ targets tends to zero. The resulting threshold on $q$ is large.

## Infinite prescribed-prefix consequence

Start from any finite nonnegative $B_3$ set $F$. Given the current maximum $H$ (zero if empty), take a sufficiently large prime $q>3H+3$ and put $T=10(M^3+H+1)$. Append $T+B_q$. Triple sums with $j\in\{0,1,2,3\}$ new entries occupy disjoint intervals by $j$, because the nontranslation part is in $[0,3(M^3+H)]$. If both sides have the same $j=1,2$, different new sums have gap greater than $3H$, more than the old summands can offset. Equal lower-order sums identify each multiset by padding. The cases $j=0,3$ hold directly.

Choose successive primes large enough for previous intervals to precede the next $T+W_q$ and for the previous cardinality divided by $q$ to tend to zero. The union extends the prescribed prefix and has positive $\limsup_{n\to\infty} A(n)/n^{1/3}$, since $q$ new points enter by $T+M^3=O(q^3)$. It has zero liminf on the subsequence just before the next block. Every $T+W_q$ retains all its actual six-distinct witnesses forever. An inclusion-maximal $B_3$ extension obtained by testing the remaining nonnegative integers successively also retains these witnesses and the positive normalized limsup.

Wang and Yang, [*Infinite Generalized Sidon Sets with a Negative Answer to a Problem of Szemerédi*](https://arxiv.org/abs/2611.01871), Theorem 1.1, establish a prescribed-prefix construction with normalized limsup $1/3$ for $B_3$. The additional conclusion derived here is robust local saturation throughout almost all integer sites at each dense scale, compatible with the lower-order gap conditions. The inter-block gaps leave the unrestricted positive-liminf problem open.
