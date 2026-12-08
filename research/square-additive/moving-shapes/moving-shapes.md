# A rational family with three complete rows and three complete columns

In this family the row and column shapes both vary, even after separate translations and scalings. It gives five distinct rows and five distinct columns with 21 square sums over $\mathbb Q(t)$. Rational choices arbitrarily close to $t=3$ give positive-label examples after a small opposite translation of the two sets and clearing square denominators. The first three rows can be extended to arbitrarily many complete columns for those rows, and the first three columns admit arbitrarily many complete rows for those columns.

## Both elliptic curves

Take the three row labels $A=(0,s^2-1,t^2-1)$ and first column 1, with $1<s<t$ rational, or $s=2$ and $t$ an indeterminate. On $E:y^2=\prod(x+a_i)$ put

$$P=(1,st),\qquad H=((1+s)(1+t),(s+t)(1+s)(1+t)).$$

The tangent rule gives $2H=P$. Let $B_m=x(mP)$. For every finite $mH=(u,v)$ with $v\ne 0$, direct doubling gives an explicit square root of $B_m+a_i$,

$$\frac{(u+a_i)^2-(a_j-a_i)(a_k-a_i)}{2v},\qquad\{i,j,k\}=\{1,2,3\}.$$

For positive rational $1<s<t$, the seed $P$ has order three exactly when $1/s+1/t=1$, order four exactly when $1/s^2+1/t^2=1$, and otherwise has infinite order. Indeed $P$ is a double and $E$ has full rational two-torsion. Mazur’s classification bounds the order of a double in the rational torsion subgroup by four, and $P$ has nonzero ordinate. The first doubled abscissa is

$$x(2P)=\frac{(s^2+t^2-s^2t^2)^2}{4s^2t^2}.$$

Order three is equivalent to $x(2P)=1$. This gives one of $|(1/s)\pm(1/t)|=1$, and the stated positive ordering selects the sum. Order four is equivalent to a nontrivial two-torsion double in the real identity component. Its only finite two-torsion abscissa is zero, which yields the second criterion. [Mazur and Nagell–Lutz, Theorems 24.20–21](https://math.mit.edu/classes/18.782/2023sp/LectureNotes24.pdf)

Take $s=2$ and the first five $B_m$. They are pairwise distinct as functions, since $P$ has infinite order at $t=3$ and the specialization is smooth. Use the elliptic curve $E':y^2=\prod_{m=1}^3(x+B_m)$. Its marked point $Q=(0,\prod_{m=1}^3\sqrt{B_m})$ uses the displayed rational root formulas. It is a double over $\mathbb Q(t)$. On any split cubic, a finite point $(x,y)$ with all $x+c_j$ squares has an explicit half: choose $r_j^2=x+c_j$ with $\prod r_j=-y$, put $L=\sum_{i<j}r_ir_j$, and take $(x+L,-y-L\sum r_j)$. The tangent equations verify the formula. Hence every finite multiple of $Q$ gives a row with three square sums.

At $t=3$, the dual columns are $1,529/144,8567329/148225$. Their square-root denominators divide $D=4620$. After scaling $X=D^2x$, $Y=D^3y$, the dual cubic has integral coefficients. If the coefficient of $X^2$ is $a_2$, the transformation to the short integral Weierstrass model sends $X$ to $9X+3a_2$ and $Y$ to $27Y$. The reduced doubled abscissa on that short model has denominator $4{,}532{,}117{,}041$. The Nagell–Lutz theorem therefore gives infinite order for $Q$ at $t=3$ and over the function field. In particular both groups supply arbitrarily many distinct abscissas, with only finitely many overlaps to discard.

For the displayed five-row family append $x(2Q)$ and $x(3Q)$ to $A$. The examples in the accompanying JSON verify distinctness and positivity at $t=3$ and $4$. The normalized initial row ratio is $(t^2-1)/3$. The normalized initial column ratio $(B_3-B_1)/(B_2-B_1)$ is $1212350976/57066625$ at $t=3$ and $5564416/1157625$ at $t=4$, so both shapes vary. Each of the four remaining corner entries is a nonsquare at $t=3$. It follows that each is nonsquare over $\mathbb Q(t)$, since a rational-function square regular and finite there specializes to a rational square. A different choice of rational parameter can change those four conditions.

## Specialization search

Write $s=b/a$, $t=c/a$ and take all primitive positive triples $a<b<c\le22$. For each of the 1,331 nontorsion seeds (1,336 primitive seeds in total), we generated eight columns and took every triple among the first six as a dual elliptic curve. On each curve we formed all signed combinations of its three marked row points with coefficients of absolute value at most three, identifying overall sign and omitting the zero vector and the three signed unit pairs. Any new candidate whose abscissa passed at least one additional column would give a new row with four square sums.

The sieve retained reduction to infinity at every good prime and checked all surviving abscissas by exact rational arithmetic. Across 26,620 anchor presentations and 4,472,160 coefficient sign-pairs, 143,749 candidates survived. Of these, 119,790 were known rows, 23,958 gave infinity and one failed the exact fourth-square check. The five degeneracies are exactly the reciprocal triples classified above. This search leaves higher sections, other generators and other rational parameter values available.
