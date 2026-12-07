# Counting lost physical equations on the anchors improves integral rank

Fix a finite B₃ row of n distinct sites, bin its distinct-site triple sums by residue modulo s and by a physical interval of width Hs, and let E be the original within-bin edges with six distinct sites. Work on any subset U of sites, in the same bins, and remove J edges of E supported inside U. Outside equations may also be present. Let L in ℤᵁ contain all surviving inside rows, and choose greedy site generators of ℤᵁ/L. Let m denote their number, B the number of nonempty bins on U, and M=binom(m,3). The case B=0 has at most two sites. The following bounds use only the actual anchor sites.

* With J=0, **m≤3B+2** regardless of |U|. At a fixed number of physical/residue bins this is an absolute bound even as the row size grows.
* With arbitrary deleted edges, for m≥6 and l=floor(m/3)≥2 one has

      2B(l−1)J ≥ binom(m,3) binom(m−3,3) max(l−B,0).

  In particular m≤max(6B−1,5+(144BJ)^(1/6)) for B≥1.
* At every H one also has

      M(M−B) ≤ 2B(72Hm²+J).

  In particular m=O(1+B^(1/3)+(BH)^(1/4)+(BJ)^(1/6)). For cubic diameter ≤Dn³, Hs≤Dn³, and J=0, this gives O_D(1+nH^(−1/3)+n^(3/4)), improving the overlap term n^(5/6). Use the smaller of this bound and 3B+2.

## The anchor subrow

Distinct masks on the selected sites have distinct sums in the quotient, by [the kernel-checked integral selection](OrderedIntegralAnchors.lean). In particular no two disjoint triples of selected sites in the same bin can be connected by a surviving edge, since their sums would then agree. This holds even if the quotient uses more relations than the surviving inside rows. It makes the total set of lost inside edges a budget for every disjoint equal-bin pair on the anchors.

If there are no deletions, partition 3l anchors into l disjoint triples. All l bins must differ, giving the first bound.

For J>0, choose a uniform random ordering of the m anchors and use the l consecutive disjoint groups of three, ignoring at most two remaining anchors. Among the l groups the number of bin-equal unordered pairs is at least l(l−B)/(2B), by Cauchy–Schwarz on bin counts. Each pair is a deleted edge. Any particular unordered pair of disjoint anchor triples occurs with probability l(l−1)/(binom(m,3)binom(m−3,3)). Taking expectations gives the second display. If m≥6B then l≥2B, (l−B)/(l−1)≥1/2, and the product of binomial coefficients is at least (m−5)⁶/36. This proves the explicit max bound; when the deletion budget vanishes use the sharper partition argument.

For the third display put all M anchor triples in their bins. Equal-bin unordered pairs number at least M(M−B)/(2B). Disjoint ones cost deletions. Overlapping ones produce nonzero multipliers k with 1≤k<H and at most 72m² ordered records per physical defect, by the [fixed-defect collision bound](PopularStepTripleMarginals.md) on the m-site row itself. If M<2B then m≤2+(12B)^(1/3). Otherwise M²≤4B(72Hm²+J). For m≥4 we have M≥m³/24. Comparing the two positive terms on the right proves the estimate. The counting argument needs no assumption about how the anchors are distributed, and no independence of edge losses.

## Physical consequences

For the full row translated to start at zero, B≤4Dn³/H. With s fixed, let w(n)→∞ grow as slowly as desired, with w(n)=o(n³), and choose H on the order of n³/w(n); for all sufficiently large n the budget Hs≤Dn³ holds. Then all actual defects have size O_s(n³/w(n))=o(n³), yet only O_D(w(n)) original site coordinates generate the entire integral quotient. The same bound applies on every subrow in these global bins, even a subset chosen after the full graph is known. It gives vanishing relative anchor count once the subrow size dominates w(n). For arbitrary steps use B≤2s+3R_U/H where R_U is the physical diameter of the chosen subrow.

For baseline corruptions or for the [single hereditary sample](HereditaryShortDefectSample.md), insert the proven upper bound on missed full-graph primitive edges in place of J. For example J≤(β+6κ)Hn³ and B≤5Dn³/H imply m=O_D(1+n³/H+n(β+κ)^(1/6)), uniformly for all subrows. The alternative n^(3/4) estimate also holds uniformly with the same error term and improved local bin counts when appropriate. Even a bounded number of abstract generators can coexist with large integer defects and with row-dependent equations. These conclusions alone do not settle the infinite bounded-cubic question.
