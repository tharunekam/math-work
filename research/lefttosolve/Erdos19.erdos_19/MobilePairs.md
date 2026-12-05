# Absorbing an uncovered line after one swap

In the uniform high-rank case the two-line count leaves at most one uncovered line. Suppose $x$ is the only one. In a color class in which $y$ is the only line meeting $x$, replacing $y$ by $x$ preserves the class size and makes $y$ the uncovered line. Take two such classes with distinct, disjoint blockers $y,z$. Apart from those two classes, every original class is still available in each of the three states with uncovered line $x$, $y$, or $z$.

Let $G$ be any collection of untouched classes of at most two lines. If a class prevents absorption in all three states, at least one of its lines meets two of $x,y,z$. Classes are disjoint as collections, so different classes charge different lines. For the intersecting pairs $(x,y)$ and $(x,z)$ the common-neighbor count is at most $\lfloor(n-1)/(r-1)\rfloor+(r-1)^2$. For the disjoint pair $(y,z)$ it is at most $r^2$. Hence if

$$|G|>2\bigl(\lfloor(n-1)/(r-1)\rfloor+(r-1)^2\bigr)+r^2,$$

some untouched class accepts one of the three possible uncovered lines. Adding that line gains one unit of packing savings. The existence of the mobile blockers and the lower bound on the number of untouched small classes are additional hypotheses. For fewer such classes the counting argument leaves the case open.

The Lean statement in `MobilePairs.lean` gives the absorption site as an existential witness.
