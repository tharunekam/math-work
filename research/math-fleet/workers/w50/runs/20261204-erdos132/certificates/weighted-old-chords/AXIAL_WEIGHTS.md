# Axial classes and weighted observer rows

Keep the notation of WEIGHTED_OLD_CHORDS.md. This refinement weights a representative according to the size of its dihedral class and according to its radius. Under $R\le1$ it yields
$$
 n\ge\left(\frac{1}{6+2\sqrt2}-o(1)\right)j^2
 \quad\text{for odd order},\qquad
 n\ge\left(\frac{1}{33+11\sqrt2}-o(1)\right)j^2
 \quad\text{for every order}.
$$

Here and below a class size $s_i$ counts ordinary rotation cosets in the *full* dihedral class, including a conjugate coset that might have no actual sites. Set $s_i=1$ for an axial observer $p$ with $p/\bar p\in G$ and $s_i=2$ otherwise. Indeed the two ordinary cosets are $pG$ and $\bar pG$. Let $U$ be the sum of $s_i$ over the unit-radius classes and $F$ the sum over nonunit noncentral classes. Put $T=U+F/2$.

## Edges and coincidences

For odd order choose $(L,C,\delta)=(4,8,0)$. For arbitrary order choose $(22,44,2)$, omitting the old distances one and two if present. Omitting the diameter ensures that all remaining old-hit sites each give two ordered torsion solutions, so $L=22$. The center and diameter exclusions cost at most $\delta$ lengths altogether.

Each noncentral off-unit site sees at most $LU$ sites on the unit circle at the retained old distances, and at most $LF$ off the unit circle and away from the center. The latter edges are counted twice when summed over off-unit sites. With $k$ sites off the unit circle and center indicator $c$, the $P$ frequent retained old lengths consequently satisfy
$$
 P(k+1)\le(k-c)\bigl(L(U+F/2)+c\bigr).
$$
Since $L$ is even, $LT$ is integral. Thus $\ell\le R+\delta+LT$. When $F=0$, every old length apart from the discarded exceptions is rare directly.

Two distinct marked vertices $x,y\in G$ have equal distance to a nonzero observer $p$ only when $p/\bar p=xy\in G$, by reflection about the radial line through $p$. Hence a nonaxial row has $j$ different entries. An axial row has ordered coincidence count at most $2j$. In general the diagonal contribution of class $i$ is at most $2j/s_i$. Distinct unit-radius classes have disjoint rows: equality of a unit chord from $p$ and $v$ forces $v/p\in G$ or $v/\bar p\in G$, by the equality of unit-circle traces up to inversion. Other distinct classes have at most $C$ ordered coincidences.

For real $a,b\ge0$ weight each unit representative by $a\,s_i$ and each nonunit representative by $b\,s_i$. Cauchy on the resulting histogram of the $Z=D+1$ possible labels yields
$$
 j^2(aU+bF)^2\le
 Z\left[2j(a^2U+b^2F)+C\{2abUF+b^2(F^2-F)\}\right]. \tag{2}
$$
The final $-F$ follows from $\sum_{i\ {\rm nonunit}}s_i^2\ge F$. Empty measurement labels and the possible zero value cause no problem.

## A lower population under one rare distance

Suppose $R\le1$ as $j\to\infty$. The lower estimate $\ell\ge(j-1)/2$ implies $T\ge(j/2-O(1))/L$. In (2) take $a=1$, $b=1/\sqrt2$ and set $u=U/T$ and $h=\sqrt2-(\sqrt2-1)u$. Then $aU+bF=Th$ and $a^2U+b^2F=T$. After discarding the negative $-b^2F$ term and using $C=2L$, $Z\le n/2+1$, one obtains
$$
 \frac{n+2}{j^2}
 \ \ge\ \frac1L\frac{h^2}{2+h^2-u^2+o(1)} .
$$
The error is uniform in $u\in[0,1]$. Differentiation gives derivative sign $\sqrt2u-2(\sqrt2-1)$, so the minimum of $h^2/(2+h^2-u^2)$ occurs at $u=2-\sqrt2$ and equals $2/(3+\sqrt2)$. This proves the two main coefficients. The bounds are sufficient thresholds; no extremal configuration achieving either constant is asserted.

## Exact finite arithmetic

For $j^2>CZ$ write $G_0=j^2-CZ$. Applying (2) at $(1,0)$ and $(0,1)$ gives
$$
 U\le2Z/j,\qquad F\le Z(2j-C)/G_0 .
$$
For $U,F>0$, (2) for *every* $a,b\ge0$ is equivalent to these inequalities together with
$$
 UF G_0^2\le (2jZ-j^2U)\,[Z(2j+C(F-1))-j^2F]. \tag{3}
$$
Indeed, after moving the left side of (2) to the right, the coefficient of $ab$ is negative. The resulting quadratic is nonnegative on the nonnegative quadrant exactly when its two diagonal coefficients are nonnegative and the squared half-cross coefficient is at most their product. This also covers a zero diagonal by a limit, or by testing arbitrarily large ratios $a/b$.

For each integer $U\ge1$ with $jU\le2Z$ it suffices to test the smallest positive integer $F$ satisfying $2L U+L F\ge 2(\ell-1-\delta)$. In (3) the left hand side increases with $F$ and the second factor on the right decreases with $F$. If a chart is possible at $Z$ it remains so when $Z$ increases, directly from (2), whose right side has nonnegative coefficients before expanding. The finite search checks the largest excluded $Z$, then exhibits a first arithmetic chart one unit later. A chart only identifies where these numerical inequalities cease to give a contradiction.

| Marked sites $j$ | Known $\ell\ge$ | Odd order, guaranteed through $n$ | Every order, guaranteed through $n$ |
|---:|---:|---:|---:|
| 101 | 50 | 1,159 | 235 |
| 101 | 100 | 1,659 | 315 |
| 1,009 | 504 | 115,367 | 21,133 |
| 1,009 | 1,008 | 164,647 | 30,127 |

The retained primary case and symmetry replay check 161 exact configurations in integral cyclotomic fields, 109,837 unordered pairs, 4,025 weighted choices and 12 nonvacuous instances of the determinant inequality. The companion integer program computes every entry in the table. FoldedClassTable.lean contains transparent stock-kernel computations for the exclusions. A dedicated kernel receipt for that file and a formal transfer of the symmetry and half-charge argument are separate from the completed ordinary proof. The simpler canonical odd-order linear-loss theorem has its own five source modules.

The finite-to-real argument and asymptotic derivative were independently audited by the W50 geometry worker formal_next.
