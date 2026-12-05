# A six-point orbit decomposition and forced horizontal rotations

Use the original signed group $G=\mathrm{SL}_2(\mathbb Z/n)$ for $n\ge2$, the given four generators, and the distance $d$ from its identity. Let $D=\operatorname{diag}(1,-1)$ and $\theta(g)=DgD$. This automorphism takes $S,T$ to $S^{-1},T^{-1}$ and preserves the Cayley graph. The two isometries
\[
 F_S(g)=S\theta(g),\qquad F_T(g)=T\theta(g)
\]
are involutions. Each moves the root one step, hence changes $d(g)$ by at most one. Their product is left multiplication by $ST^{-1}=\left(\begin{smallmatrix}0&-1\\1&-1\end{smallmatrix}\right)$, which has order exactly three at every level $n\ge2$. Thus they generate a dihedral group of order six. Its two nonidentity rotations have no fixed vertices.

## The exact sizes and local polynomials

For $g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ the condition $F_S(g)=g$ is exactly $c=a$, $d=-b$, $-2ab=1$. This has no solution at even levels. At odd levels it has one solution for each unit $a$, with $b=-(2a)^{-1}$. The other reflections are conjugate to $F_S$. No point is fixed by two different reflections, because their product is a nontrivial rotation. The three-point exceptional orbits are copies of the transitive degree-three action and each contains one $F_S$-fixed element. Thus the number of three-point orbits is exactly $\varphi(n)$ when $n$ is odd and zero otherwise. All other orbits have six points.

Walk around a regular orbit by alternating the two involutions. At even $n$ the six consecutive heights differ by exactly one, because reduction to level two gives the parity of every original word spelling. If $m$ is the minimum on that orbit, its contribution to the full sphere polynomial is $X^m$ times one of precisely four polynomials:
\[
 1+2X+2X^2+X^3,\qquad
 1+3X+2X^2,\qquad 2+3X+X^2,\qquad 3+3X.
\]
A range of three forces one ascent then one descent through all three increments. A range of two splits the three vertices of the extremal parity between the two end layers while the other parity contributes three to the middle. A range of one alternates. These arguments also show why the range cannot exceed three.

At odd levels, equal consecutive heights are allowed. The normalized local profile of *every* orbit is still log-concave. A six-cycle of range three again contributes $(1,2,2,1)$. In range two the middle layer has at least two vertices, one on each arc between a minimum and a maximum. The end counts therefore sum to at most four, so their product is at most four and is bounded by the square of the middle count. Range zero and one are immediate. On an exceptional three-point orbit the involutions form a length-two path with loops at its endpoints. A range of two forces the profile $(1,1,1)$, and the smaller ranges are immediate.

The pinned Lean compiler independently checked the four even profiles for all six normalized heights, the general six-point and three-point log-concavity inequalities, and the radius-three bound. The two log-concavity checks use no axioms. These checks address the enumerative assertions about local height sequences; the arithmetic action and its fixed points are given above.

## Horizontal signed rotation squares at every odd modulus

A fixed point $g$ of $F_S$ satisfies $\theta(g)=S^{-1}g$. Because $\theta$ preserves the marking, $g$ and $S^{-1}g$ have exactly the same distance. Their lower-left entries are respectively $a$ and $-a$, both units. Therefore neither matrix nor its negative can be represented by a word using only $T,T^{-1}$. Flipping one rotation sign in a shortest spelling negates its endpoint without changing its length. It follows that the whole *actual signed* left rotation cycle
\[
             g,\quad Sg,\quad -g,\quad S^{-1}g
\]
lies in one original sphere. The two opposite points $g,-g$ are fixed by $F_S$. Neither of the other two is fixed since this would force $2a=0$. Distinct sign classes of units give distinct rotation cycles by the fixed matrix equations. There are therefore at least $\varphi(n)/2$ such cycles, comprising $2\varphi(n)$ vertices. Inversion gives the corresponding right rotation cycles, preserving heights.

For $a=1$ the fixed point has an especially large radius. Its matrix is
\[
 \begin{pmatrix}1&-1/2\\1&1/2\end{pmatrix}
 =\begin{pmatrix}1&0\\1&1\end{pmatrix}T^{(n-1)/2}.
\]
The first factor has a three-letter spelling. The antipodal translation estimate hence gives a forced all-horizontal rotation cycle at radius at least $(2/\log\alpha)\log n-O(1)$ for **every** odd $n$, where $\alpha=((3+\sqrt{13})/2)^{1/4}$. At level 109 all four of these matrices have radius 30; its global peak is 24 and its diameter is 32.

## What aggregation preserves

Every original sphere is the sum of the above shifted log-concave profiles. Counting only orbit minima loses part of the distance information. For $n=5$ the numbers of distinct orbits with successive minima are $1,2,4,4,3,4,2,2$, exhibiting a genuine valley. The original signed sphere sequence is $1,4,11,18,22,20,20,16,6,2$. At $n=23$ the orbit-minimum counts at radii 12,13,14 are $332,329,348$ while the signed counts there are $1398,1918,2016$. The minimum on an orbit is its distance from the orbit of the identity in the quotient by this isometric dihedral action. In particular these examples refute an attempted transfer based solely on unimodality of that quotient's sphere sizes. The original statement remains open.

An independent enumeration applied all four original right generators to actual signed matrices and covered 17,766,654 vertices across 90 moduli. It verifies every group action, exceptional orbit, forced plateau, local profile and reconstructed original sphere count on those inputs, with all local counts and shifts preserved.

[Exact native Lean output](https://github.com/tharunekam/math-work/blob/4c594ecf6d1cb32011643741505eb1aedadbf929/research/math-fleet/workers/w248/receipts/hexagon-profiles-native.json) · [Finite checker source](https://github.com/tharunekam/math-work/blob/c83c6bbe81c610da649cb5447f38b7298be91721/research/math-fleet/workers/w248/geometry/HexagonProfiles.lean) · [Full signed enumeration](https://github.com/tharunekam/math-work/blob/72fd781d54cb7eee71929fd71b6916341c831d6b/research/math-fleet/workers/w248/geometry/hexagon_survey.cjs) · [Levels 2–45](https://github.com/tharunekam/math-work/blob/3fb8c4ab49f666d8145a7ac23543e5958143fb36/research/math-fleet/workers/w248/enumeration/hexagon-orbits-2-45.json) · [Further levels through 128](https://github.com/tharunekam/math-work/blob/2e248a8f85f52ca11eb917100c624202657aad38/research/math-fleet/workers/w248/enumeration/hexagon-orbits-46-85-and-selected-to-128.json) · [All-modulus antipodal translation](https://github.com/tharunekam/math-work/blob/96df1c62688f8dc2a1282335403a59d66a4ae07c/research/math-fleet/workers/w248/structure/antipodal-translation-bound.md)
