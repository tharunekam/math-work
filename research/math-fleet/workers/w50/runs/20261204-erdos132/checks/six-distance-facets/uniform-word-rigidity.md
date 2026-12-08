# Rigidity of the three uniform small-distance words

The three abstract words with uniform multiplicities at twelve or thirteen sites have counts eleven or thirteen in every realized distance class. The argument below recovers the underlying geometric models directly from the words. It uses only distance preservation, distinctness of the sites, and elementary Euclidean geometry.

## Twelve points with a vertex removed from a regular 13-gon

Word 12 at order 12, numbered from zero, is `001232451431032421545545343022544303213501410054112125035201230345`. List its sites in the order `[9,2,0,1,3,8,11,4,7,10,6,5]`. For separation $j=1,\ldots,11$, every surviving pair $P_i,P_{i+j}$ has the following respective distance label.

```
[0,1,5,3,2,4,4,2,3,5,1]
```

Write $D_j=|P_i-P_{i+j}|$. In particular $D_3=D_{10}$, $D_5=D_8$, and $D_2=D_{11}$. If three consecutive sites are collinear, equality of the first two steps and distinctness imply $D_2=2D_1$. Every consecutive triple then attains equality in the triangle inequality and the entire path is equally spaced on a line. This contradicts $D_3=D_{10}$.

The triangles $P_0P_1P_2$ and $P_1P_2P_3$ are congruent and noncollinear. There is a plane isometry $T$ taking the first ordered triangle to the second. It satisfies $T(P_i)=P_{i+1}$ along the whole path. Indeed, once three consecutive sites are matched, the image of the next point and its prescribed successor agree in their distances to those three noncollinear sites, because the distances at lags 1, 2 and 3 are constant. Three such distances determine a point.

To exclude an orientation-reversing isometry, let $u=P_1-P_0$ and $v=P_2-P_1$. Its orthogonal linear part would be a reflection, whose square is the identity. The step vectors would therefore alternate between $u$ and $v$. Set $s=u+v$ and $l=|u|=|v|$. Distinctness of $P_0,P_2$ gives $s\ne0$. From $\langle u,s\rangle=|s|^2/2$, the even and odd displacement squares from $P_0$ are

$$
D_{2j}^2=j^2|s|^2,\qquad
D_{2j+1}^2=j(j+1)|s|^2+l^2.
$$

Now $D_{10}=D_3$ gives $l^2=23|s|^2$, while $D_8=D_5$ gives $l^2=10|s|^2$, a contradiction. A translation also contradicts $D_{10}=D_3$. Thus $T$ is a nontrivial rotation.

In complex coordinates the sites have the form $C+wz^i$ for $|z|=1$, $w\ne0$. The equality $D_{11}=D_2$ implies $z^{11}=z^2$ or $z^{11}=z^{-2}$, since two unit complex numbers equally far from 1 coincide or are conjugate. The first alternative gives $z^9=1$ and repeats a site. The second gives $z^{13}=1$. As thirteen is prime and $z\ne1$, the twelve points are exactly twelve vertices of a regular 13-gon.

## Full cyclic models

In the thirteen-point uniform word, the stored cyclic coordinate slots exhibit an order-13 cyclic permutation of the sites that preserves every distance label. In the other twelve-point uniform word, the eleven rim slots exhibit an order-11 cycle preserving every label and fixing the remaining site. The exact edge identities that implement both permutations were verified in the [whole small-order coordinate catalogue](https://github.com/tharunekam/math-work/commit/bb9d7fc22c971e943324b840b9c114a5a5ae1e33).

A finite subset of a line has at most two isometries, as its two extreme sites determine the action. Hence either realization spans the plane. A label-preserving permutation of these sites extends to a unique plane isometry by choosing three noncollinear sites. The isometry has the same order as the permutation, since its indicated power fixes three noncollinear sites and no smaller positive power fixes the prescribed cycle. A nonidentity finite-order plane isometry of odd prime order is a rotation. The transitive orbit gives a regular 13-gon or a regular 11-gon; the additional fixed site in the latter case is its center.

Together with the axial and dodecagon Gram reductions, these arguments fix the unordered squared palette up to common scaling for all eighteen small-order words. Transferring that assertion to all point configurations at these orders still requires the abstract colouring catalogue's geometric coverage.
