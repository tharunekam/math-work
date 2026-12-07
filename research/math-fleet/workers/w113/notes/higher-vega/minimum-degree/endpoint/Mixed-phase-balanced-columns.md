# Sparse halves on mixed circular columns, including split endpoint weights

Write the cyclic host as \(C_k=\mathrm{Cay}(\mathbb Z/(6k),\{\pm k,\ldots,\pm(2k-1)\})\). Site \(ak+r\) has column \(r\) and phase \(a\bmod3\). Sites on one column form a physical six-cycle. An earlier site of phase \(i\) joins both sites of phase \(i+1\) in every later column. We allow zero-mass sites, and require degree at least \(1/3\) only at occupied sites.

**Theorem.** Suppose in each column the three phase masses are equal, possibly with different splits between opposite sites. For every such probability weighting there is a true half of unordered edge mass at most
\[
                     M=(5-\sqrt{13})/72<1/50 .
\]
The same upper bound holds for finite graphs mapping to this weighted host with minimum degree at least \(n/3\), in the usual \(n^2\) normalization. The hypothesis on phase masses applies to the induced capacities of the map. Full and partial columns can occur in any order. In particular all proper weighted paths on three or four consecutive sites described below can be interspersed with arbitrary full columns. The conclusion extends the [full-site cyclic equality theorem](Cyclic-equality-family.md).

## Missing sites and phase balance

A column of total mass \(p\) has phase mass \(u=p/3\). Every one of its sites sees exactly \((1-p)/3\) outside its column. Hence each occupied site has at least \(u\) of neighbours on its own six-cycle. A full column has all six local degrees exactly \(u\), since the sum of its six local degrees is \(2p\). Neighbour equations around the six-cycle force all six weights \(u/2\).

A partially occupied column has the support of a three-vertex path or a four-vertex path. For an elementary verification, divide all weights by \(u\), so each opposite pair has mass one. If a site is missing, the other five form a path. Its two endpoints cannot both be occupied, because either endpoint forces its only neighbour to have mass one, leaving the other endpoint, opposite that neighbour, with mass zero. Thus all occupied sites lie in four consecutive positions. Each phase occurs, so three or four sites occur. Three must form a path, since the degree condition excludes isolated occupied sites. Four form a path whose endpoints are opposite. In path order the respective weights are \(ru,u,u,(1-r)u\), \(0\le r\le1\). End values subsume the three-site case. Conversely all these columns satisfy the local minimum-degree requirement.

For full columns the three edge densities between pairs of phases are \(1/2,1/2,1/2\). For a path they are \(r,1-r,1\) in some order. Consequently their mean is at most \(2/3\), and one of the cyclically oriented pairs always has density at most \(1/2\).

## Columns of moderate or small mass

Put \(L=1/6\) and let \(u\) be the largest phase mass of any column. Translating the original cyclic indices lets any heaviest column be first. At any such seam each global phase is independent of mass \(1/3\). Select one entire phase \(i\), then fill \(L\) from phase \(i+1\) in column order. A selected vertex in phase \(i+1\) sees all earlier phase-\(i\) mass and none of its later phase-\(i\) mass. Within a partly selected column one can take a proportional subweight.

If \(u\le L/2\), choose \(i\) uniformly from the three phases. For a column of phase mass \(v\) from which \(y\) is selected, the mean cost within that column is at most \(2vy/3\). Cross-column terms are exactly the product of each selected column portion and the preceding phase mass. When a column is full, the excess above its contribution to \(L^2/2\) is at most \(v^2/6\). For the final partially used column it is at most \(2vy/3-y^2/2\). In total the expected cost is at most
\[
   L^2/2+uL/6+(uy-y^2)/2
   \ \le\ L^2/2+uL/6+u^2/8
   \ \le\ 59/3456 .
\]

If \(L/2\le u\le L\), start at a heaviest column and use a phase pair of density at most \(1/2\) there. Its contribution is at most \(u^2/2\). The remaining target \(z=L-u\le u\) interacts with this first column by exactly \(uz\). Among the remaining columns its additional cost is at most \(uz\). To prove the latter bound, a partly used first remaining column of phase mass \(v\) costs at most \(vz\le uz\). If that column is fully consumed, its own cost and the outgoing cost to later selections sum to at most \(v^2+v(z-v)=vz\). The induction bound on the rest is \(u(z-v)\), and \(vz+u(z-v)\le uz\) since \(z\le u\). The half therefore costs at most
\[
          u^2/2+2u(L-u)\le 2L^2/3=1/54 .
\]
Both bounds lie strictly below \(M\).

## A heavy partial or full column

Suppose \(p=3u\ge1/2\). If a heaviest column is a path, choose the heavier endpoint in its split phase. It has mass at least \(u/2\). Of the two single-site middle phases, one is nonadjacent to that endpoint. Take this entire global middle phase, then take \(L\) from the split phase in the heavy column, starting with the non-neighbour. The heavy column may be first or last. Choose the seam so that the filled phase has no neighbours in the chosen middle phase outside the heavy column. Indeed for cyclically successive phases \(i,i+1\) the earlier one joins the later one only in that orientation. The two seam choices realize both possible orientations for the selected pair. Each global phase still has mass \(1/3\). The only paid mass is at most \(\max(0,L-u/2)\), at a cost rate of at most \(u\), giving
\[
                u(L-u/2)=p(1-p)/18\le1/72 .
\]

If a heaviest column is full, the prefix selector costs exactly \(uL/2=p/36\). A second physical half selects three alternating sites of this column and a normalized true half from the remaining columns. A light vertex sees exactly one of those selected heavy sites with weight \(p/6\). The light columns still have the same phase balance and the same local path or six-cycle conditions upon renormalizing. If the result holds for them, the total is at most \(p(1-p)/12+(1-p)^2M\). When \(p=1\) the alternating sites already form an independent half. For \(1/2\le p\le (5-\sqrt{13})/2\), use \(p/36\). For larger \(p\), the second bound is at most \(M\) because \((1-p)/(12(2-p))\le M\). This proves the theorem by induction. The finite graph conclusion follows by concave two-coordinate rounding.

The exact physical checker reconstructs original cyclic adjacency, includes zero internal weights, and tests candidate half selectors on individual sites. The general bound follows from the column proof above.