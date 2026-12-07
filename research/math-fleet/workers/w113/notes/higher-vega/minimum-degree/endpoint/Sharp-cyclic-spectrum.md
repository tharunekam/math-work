# The exact sparse-half maximum for every fully occupied cyclic index

Let \(C_k=\operatorname{Cay}(\mathbb Z/(6k),\{\pm k,\ldots,\pm(2k-1)\})\). Give its vertices nonnegative real capacities of total mass one, and require all \(6k\) host neighborhood masses to be at least \(1/3\). By the [cyclic degree equations](Cyclic-equality-family.md), each site in one residue column has the same capacity. Conversely every such choice satisfies all degree equations with equality. For a capacity vector let \(\beta\) be the least unordered edge mass of a true half, with arbitrary real selectors in the capacity box.

**Exact fixed-index theorem.** Define \(t_1=0\) and
\[
       t_k=\frac{1-t_{k-1}+\sqrt{1+t_{k-1}}}{3-t_{k-1}}
                      \qquad(k\ge2).
\]
The maximum of \(\beta\) for \(C_k\) is \(t_k/36\). Every maximizing column weighting for \(k\ge2\) has one column of mass \(t_k\). Its remaining columns are a maximizing weighting for index \(k-1\), scaled by \(1-t_k\). Conversely every permutation of the resulting list of \(k\) positive masses maximizes. The one-column weighting at index one has mass one and an independent half.

The first two positive sharp values are \(1/54\) for \(k=2\) and \((1+\sqrt{15})/252\) for \(k=3\). The values increase strictly to
\[
                  \sup_k\max_{C_k}\beta=\frac{5-\sqrt{13}}{72}.
\]
Thus the previous uniform upper bound is the exact supremum. No finite index attains that all-index value. At each fixed \(k\ge3\), positive unweighted finite blow-ups approach the real-weight maximum, and no such finite blow-up attains it. This theorem concerns the full host degree constraints; the [non-surjective regular cyclic upper bound](Regular-heavy-nine-parts.md) also allows partial columns.

## An exact composition rule for a heavy column

Move a largest column to the start by cyclic translation. Write \(p\) for its mass, \(q=1-p\), \(a=p/6\), \(r=q/3\). Its six sites each have mass \(a\) and induce the physical six-cycle. The vertices outside form three independent classes, each of mass \(r\), indexed by the opposite pair of heavy sites they see. Every exterior vertex has weighted degree \(r\) within the exterior, since it sees \(2a=p/3\) in the heavy column. Removing that column and normalizing the remaining capacities gives exactly a smaller cyclic word. Let \(\beta_L\) be its true half minimum. When \(q=0\), put \(q^2\beta_L=0\).

For **every \(p\ge1/2\)** the true original minimum obeys the equality
\[
       \boxed{\displaystyle\beta
             =\min\{p/36,\;pq/12+q^2\beta_L\}.}
\]
In particular the exact value on \(1/2\le p\le2/3\) is \(p/36\), regardless of how the exterior columns are weighted. When \(p<1/2\), the same lower argument gives \(\beta\ge p/36\).

Two feasible selections give the upper bounds. Take all of one heavy phase, all exterior vertices seeing the third heavy phase, and \(1/6\) from the second heavy phase. The first two pieces are independent and have mass \(2a+r=1/3\); there is room in the second heavy phase since \(2a\ge1/6\). Only the final piece pays, at rate \(a\), giving \(a/6=p/36\). Alternatively take three alternating heavy sites and an optimal exterior half. Every exterior vertex sees exactly \(a\) of the heavy selection. The cost is \(aq/2+q^2\beta_L=pq/12+q^2\beta_L\).

## Lower bound for every real half

Along a mass-preserving two-coordinate transfer, unordered edge mass is concave: the only potential quadratic term is a nonpositive multiple of the square of the transfer. Starting from any half, repeatedly replace two fractional coordinates by an endpoint of the feasible transfer interval with no larger cost. This terminates after finitely many replacements. It suffices to consider selectors with at most one partially filled site. The complement of a half has the same edge mass, since the whole graph is \(1/3\)-regular. Complement if needed so that the heavy selected mass \(h\) is at most \(3a\). Write \(h_i\) for its three phase masses and \(\ell_i\) for the exterior masses selected in the classes seeing those phases. Then \(0\le\ell_i\le r\) and the cross cost is exactly \(\sum_i h_i\ell_i\).

First suppose \(h_i\le a\) for every \(i\). Put \(\delta_i=a-h_i\) and \(\Delta=\sum_i\delta_i\). The total exterior selection has mass \(\ell=q/2+\Delta\). The cross cost is at least
\[
          a(q/2+\Delta)-r\Delta .
\]
For \(p\ge2/3\), \(a\ge r\), so this is at least \(aq/2\). Trimming the exterior selection down to mass \(q/2\) cannot increase its nonnegative edge mass. Consequently it costs at least \(q^2\beta_L\). For \(p\le2/3\), use exterior regularity also: the difference between the edge masses of an exterior selection of mass \(\ell\) and its complement is exactly \(r(\ell-q/2)=r\Delta\). Adding this lower bound to the cross estimate gives at least \(aq/2\ge a/6\), since \(q\ge1/3\).

Now suppose a heavy phase has mass \(x>a\). The other two heavy phases together have mass \(y\le a\). If \(x=2a\), this follows from \(h\le3a\). If \(a<x<2a\), the unique partially filled site is in that phase. All other heavy contributions are whole multiples of \(a\), and \(h-x<2a\). Each site in those other phases has a heavy neighbor carrying at least \(x-a\), because the two capacities in the exceptional phase are both at most \(a\). Thus the heavy internal edge mass is at least \((x-a)y\).

Set
\[
   x=2a-s,\qquad y=a-z,\qquad 0\le s,z\le a .
\]
Now \(\ell=3r/2+s+z\), and exterior regularity gives an internal exterior cost of at least \(r(s+z)\). The cross cost is at least
\[
                y(\ell-r)+(x-y)(\ell-2r)_+ .
\]
For this inequality, concentrate the total \(y\) on whichever of the other two exterior classes has smaller selected mass. This can only lower the product sum. Minimize the resulting charges \(0,y,x\) by filling the least expensive classes first, each with capacity \(r\). The displayed value follows because \(\ell\ge3r/2\).

Subtract \(a/6=a(a+r/2)\) from the three lower bounds together. The result simplifies exactly to
\[
    r s+rz/2-z^2+(a-s+z)(s+z-r/2)_+ .
\]
If \(z\le r/2\) every indicated contribution is nonnegative after grouping \(z(r/2-z)\). Otherwise the final term is at least \(z(s+z-r/2)\), leaving the nonnegative lower bound \(s(r+z)\). This proves cost at least \(a/6\) in the exceptional phase case. It proves the composition formula and the lower bound for smaller columns. Only the explicit exterior classes, their capacities and their regular degrees were used.

## Maximizing at fixed index and taking the limit

For \(k\ge2\), a largest mass \(p\le1/2\) has \(\beta\le5/288<1/54\) by the balanced cyclic prefix calculation. A largest mass in \([1/2,2/3)\) has exact value \(p/36<1/54\). With two columns the choice \(p=2/3\) has value \(1/54\), and allowing zero columns embeds this example at any larger index.

Let the sharp value at \(k-1\) be \(t_{k-1}/36\). For \(p\ge2/3\), at given \(p\) the exact composition is maximized by choosing an optimal exterior. The resulting upper value multiplied by 36 is
\[
           \min\bigl\{p,\;3p(1-p)+t_{k-1}(1-p)^2\bigr\}.
\]
The first function strictly increases, the second strictly decreases on \([2/3,1]\). At \(2/3\) the second is at least the first; at one it is zero. The unique crossing satisfies
\[
 (3-t_{k-1})p^2+(2t_{k-1}-2)p-t_{k-1}=0 .
\]
Its positive root is \(t_k\). Choosing such a heavy mass and any optimal exterior gives equality. Conversely attaining the maximum forces exactly this mass and then forces the exterior to maximize, since the two bounds coincide. Cyclic translation puts any designated heavy column first, and removing it preserves the cyclic order of all the others. Induction therefore allows precisely all permutations of the unique recursively specified multiset.

The crossing increases strictly with the preceding value, so the sequence increases from \(t_1=0\). The positive fixed point is determined by \(1=3(1-t)+(1-t)^2\), giving \(t=(5-\sqrt{13})/2\). Continuity, monotonicity and the strict initial inequality imply convergence from below. For a second explicit sequence, use this fixed \(p=(5-\sqrt{13})/2\) repeatedly with a final single-column tail. The \(k\)-column masses are \(p,pq,\ldots,pq^{k-2},q^{k-1}\), and the exact composition gives
\[
               \beta=\frac p{36}\bigl(1-q^{\,2(k-1)}\bigr).
\]

Rational positive column weights approximate any of these real optima. Continuity follows, for instance, by representing the box with capacities and a fixed total half as a finite family of full-set-and-pivot policies, or by taking convergent selectors and distributing an infinitesimal mass deficit within the remaining box. Scaling rational weights to integer twin classes produces proper finite blow-ups. Since the total number of vertices is a multiple of six, the one partially filled cluster in an optimal extreme selector always has an integral occupancy after scaling. Hence the real half minimum agrees with the original integral half on each such blow-up. For \(k\ge3\), equality would force its normalized three-column tail to have irrational leading share \(t_3=(1+\sqrt{15})/7\), contradicting rational cluster sizes. At \(k=2\) the ratio \(2:1\) is realized on eighteen vertices.

## Independent endpoint arithmetic on the original sites

[The exact replayer](verify_cyclic_composition.mjs) builds edges directly from the cyclic connection intervals and recomputes every weighted degree. Its minimizer enumerates full-site subsets and tests every possible remaining pivot; it prunes a branch only when its nonnegative cost cannot improve the current best or its selected mass is already too large. It compares true minima against the composition on original graphs with two, three and four columns. It separately exhausts the real-bound polynomial on an integer test grid and verifies the exterior rearrangement on individual three-class allocations. Its final sharp-index enclosures use integer bisection on the displayed quadratic, with denominator \(10^{15}\). [Exact replay receipt](cyclic-composition-replay.json)

As a concrete illustration, on the eighteen original \(C_3\) sites give each site in the three columns respectively 7, 2 and 1 vertices. This 60-vertex triangle-free graph is 20-regular, and its actual minimum on 30 vertices is **69 edges**, giving \(23/1200>1/54\). The verifier records an attaining half and the exact exhaustive minimum.
