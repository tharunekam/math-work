# Sharp threshold for affine frequency on an actual finite progression

Let p be prime, h≥2, and P={a+tq:0≤t<L} an injective physical progression in F_p, q≠0. Suppose R⊂P and f:R→V is an honest order-h Freiman map into an F_p-vector space. If
\[
 (h+1)|R|>2L+2h-2,
\]
then f agrees on EVERY original site of R with a single V-valued affine function of its actual physical coordinate. The leading density threshold is 2/(h+1), hence 2/7 for the registered sixth-Freiman maps. This works on each original short ordinary progression even if its common difference is very large as a residue mod p.

**Counting.** Let Γ be the genuine graph. Its h-fold horizontal projection is injective by the original relation, so |hΓ|=|hR|≤min(p,h(L−1)+1). A choice of affine coordinates and a linear projection to a scalar component detecting noncollinearity reduces a nonaffine map to affine dimension two without increasing the h-sum cardinality. The planar graph bound proved in quadratic-order-cap-for-nonaffine-original-freiman-rows.md gives |hΓ|≥binom(h+1,2)|R|−h²+1. Comparing the two inequalities and dividing by h>0 proves the threshold. For vector outputs a nonaffine map has three noncollinear graph points since projection onto the original axis is one-to-one; some linear functional on the vector discrepancy of the third point detects the failure. For two or fewer inputs affine interpolation always works.

More generally, the row's universal rank r satisfies
\[
 \binom{h+r}{r}+(|R|-r-1)\binom{h+r-1}{r}
 \le \min(p,h(L-1)+1)
\]
when r≥2 by the genuine joint graph argument of sharp-universal-freiman-rank-in-original-prime-rows.md. In particular dense rows on a sublinear ordinary box have a rank bound in terms of their local density, independent of the ambient-to-local scale ratio p/L. The equality of the two candidate upper bounds is unnecessary.

**Sharp examples with equality.** For each m≥2 put D=h(m−1)+1 and L=D+m=(h+1)m−h+1. In the original interval [0,L−1] use the two consecutive blocks R=[0,m−1]∪[D,D+m−1]. Set f to 0 on the first block and 1 on the second. Take any prime p>h(L−1), so every original horizontal h-sum mod p is exactly its integer sum. In a sum admitting j upper-block sites its numerical value ranges over [jD,jD+h(m−1)], and these intervals for j=0,…,h are consecutive and disjoint. Thus j, hence the vertical sum, is determined by the horizontal sum and f is genuinely order-h Freiman. Two distinct lower-block sites force any agreeing affine function to have slope 0, contradicted on the upper block. Here (h+1)|R|=2L+2h−2 exactly, at arbitrarily large L. This also saturates the sum bound because |hR|=h(L−1)+1.

**Use in a genuine multidimensional box.** Any original fiber with (h+1)|R|>2L+2h−2 is affine for every original separately Freiman output simultaneously, including its entire vector of quantities. Therefore a failure of one of the true all-affine-row geometric routines on an actual physical box needs a failing fiber with original local density at most 2/(h+1)+2(h−1)/((h+1)L). The previous exact-majority gluing threshold in two or more axes concerns compatibility across distinct affine rows and remains separate. This theorem supplies the sharp one-row input for such compatibility or bad-axis pruning.
