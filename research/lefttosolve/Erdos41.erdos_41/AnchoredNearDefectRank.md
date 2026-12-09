# All-field near-defect rank by coordinate independence, and fixed external anchors

Erdos 41, w48. Written mathematics; no new Lean receipt. This strengthens InternalNearDefectRank.md (which uses enumeration and gives logarithmic rank loss) by a different elementary argument. It also gives exact zero trades supported on twelve distinct sites, with one fixed finite anchor palette valid across arbitrarily many shells. It does not prove the unrestricted root.

## 1. Two elementary counting bounds

Let S be a true ordinary B3 set of k distinct integers, including the repeated-site convention. Put L=diam(S), let T be its distinct-site unordered triple sums, and ell=|T|=binom(k,3). All labels are injective. For d>0, write r(d)=|T intersect (T+d)|; orient each comparison high minus low. Its signed incidence row c has coefficients in {-1,0,1}, with c dot a=d. Call a comparison proper if its two triples are disjoint.

For the analogous two-site distinct-pair sum comparisons at d, the number is at most 2k. Indeed for proper comparisons P-Q=d, two comparisons sharing a positive site a have P=a+b, P'=a+b'. Then b+sum Q'=b'+sum Q. If b!=b', ordinary B3 implies b belongs to Q, impossible in a proper comparison. If b=b', injectivity of pair sums gives Q=Q'. Thus each positive site occurs at most once among proper comparisons. Nonproper comparisons have one common site and a native difference of two remaining sites; Sidon (by padding) makes the native ordered endpoints unique. There are at most k choices of common site. This proves the safe 2k bound, including cases with no native difference.

A nonproper triple comparison shares a site; delete it on both sides and use the pair bound, giving at most 2k^2 such comparisons for each d (overcount harmless). A fixed site occurs in at most 2 binom(k-1,2)<=k^2 triple comparisons at d: choose its two companions on either side, and injectivity determines the other triple. Therefore if there are more than 8k^2 comparisons at d, at least two proper comparisons have mutually disjoint supports: discard at most 2k^2 nonproper comparisons, take one proper comparison and discard at most 6k^2 meeting its support. More generally greedy packing of proper comparisons produces at least (r(d)-2k^2)/(6k^2) disjoint records when this is positive (round up).

For H>=1, partition the integer interval of triple labels of length 3L+1 into bins of H+1 consecutive integers, and write B=ceil((3L+1)/(H+1)). If bin populations are t_i, the number of positive comparisons at offsets <=H is at least

    sum_i binom(t_i,2) >= ell^2/(2B)-ell/2.               (1)

This uses only integer labels and Cauchy-Schwarz.

## 2. Coordinate independence gives rank directly, over every field

Let a be any genuine n-site B3 row of diameter L. Let v_1,...,v_n be ARBITRARY vectors over a field K, of span dimension s (not necessarily bounded integer vectors or distinct). For each proper near comparison c of positive discrepancy d<=H, take row sum cV=sum_i c_i v_i. More restrictively, take only the exact zero trades (c-c')V where c,c' are proper comparisons of the same positive d<=H and all twelve sites are distinct. Let W be the span of these latter trades, of dimension r. Work in span(v_i)/W. The images of the v_i generate this quotient, hence some subset I of k=s-r indices is independent in the quotient. This is coordinate selection, not independence of the rows of V. If two proper mutually disjoint comparisons inside I had the same d<=H, their difference would be in W but would be a nonzero combination of independent images, with all twelve coefficients +/-1. This is impossible over EVERY field, including characteristic two. Thus the triple comparisons on I obey r_I(d)<=8k^2 for all d<=H.

Use (1), with the original enclosing diameter L, so B=ceil((3L+1)/(H+1)). For k>=3, ell>=k^3/27. Either ell<=2B, giving k^3<=54B, or ell>2B, in which case ell^2/(2B)-ell/2 > ell^2/(4B). Consequently

    k^4 <= 32*729 B H = 23328 B H.

In all cases

    s-r <= max(2, (54B)^(1/3), (23328 BH)^(1/4)).         (2)

The same bound holds for the larger proper-near comparison span, since it contains the trade span. For the span of ALL near comparisons the simpler argument (one comparison in I is forbidden) gives binom(k+2,3)<=B, because all unordered triple labels with repetition in I occupy different bins. Over positive characteristic p a comparison whose coefficient vector is zero modulo p must first be divided by its maximal common power of p, after cancelling common entries. Its positive and negative coefficient sums are still equal, at most three; pad both sides to length three using a site in I. Its positive discrepancy remains an integer in [1,H] and its reduced coefficient vector is nonzero modulo p. Thus even in small characteristic no two labels in the same bin are possible for an independent quotient coordinate set. This yields s-r_all <= (6B)^(1/3).

If L<=D n^3 and 1<=H<=n^3, then (2) is O_D(n/(H+1)^(1/3)+n^(3/4)). In particular at H=n^beta for fixed 0<beta<=3 the rank deficit is O_D(n^(max(1-beta/3,3/4))). The conclusion is exact over each prime field separately, not via a determinant comparison. For V=identity, all exact trade rows annihilate both the constant vector and the actual site vector (when the latter is not constant modulo the field characteristic). This is consistent with rank at most n-2 in that case. No determinant lower bound, perturbation, minimum row, site gap or enumeration hypothesis is needed. The former weighted entropy theorem still has applications to counting actual deformation fibres; this argument concerns ranks.

## 3. Tensor comparison of actual integer label sets

Let L_j be nonempty finite distinct integer label sets, of sizes ell_j, contained in intervals of integer lengths Q_j. For d>=0 write r_j(d)=|L_j intersect (L_j+d)| and g_j(d)=r_j(d)/ell_j. Fix H>=2. The product translates of product_j L_j by the common vector (t,...,t), t=0,...,H-1, have at most product_j(Q_j+H-1) cells. Sum their occupancy squares and use Cauchy-Schwarz:

    H + 2 sum_{d=1}^{H-1} (H-d) product_j g_j(d)
      >= H^2 product_j [ell_j/(Q_j+H-1)].                (3)

All terms are nonnegative. If the product on the right without H^2 is >=b>0 and H b>=2, there is a positive d<H with product_j g_j(d)>=b/2. Indeed the weighted sum after removing H is >=H^2 b/2, and 2 sum (H-d)=H(H-1). Since all g_j<=1, each is >=b/2. This is a special case of product occupancy used in MixedOrderTensorRecurrence, with a consecutive integer shift set, and will now be combined with coordinate independence. There is no upper horizon on any one of the block sizes.

## 4. One finite recurrent palette, uniform for every target block

Fix D>=1 and 0<delta<1. Suppose there is an arbitrary sequence of genuine finite B3 donor blocks B_j, n_j=|B_j| tending to infinity, diameter <=D n_j^3. They need not be consecutive or nested. Take their squarefree triple-label autocorrelations g_j(d) as in section 3. Passing to a subsequence by countable compactness, g_j(d) converges to g(d) for every positive integer d.

Put C=3D+2, b=delta^3/(27C)^2, choose an integer H>=max(2,ceil(4/b)), and let P={1<=d<H:g(d)>=b/2}. This is a finite palette depending on the donor sequence, D,delta, not on any target. For every genuine n-site B3 target A of diameter <=D n^3 and every subset I with k>=delta n, provided k>=3 and H<=n^3, apply (3) to the squarefree triple labels of I and any sufficiently large donor B_j. Use Q_1<=3D n^3+1, Q_2<=3D n_j^3+1, ell_1>=k^3/27 and ell_2>=n_j^3/27. Both density denominators are <=C times the corresponding full block size cubed, so their product is >=b. It follows that for some d<H both normalized autocorrelations are >=b/2. Infinitely many donors give the same d for this fixed I, whence d is in P and r_I(d)>=(b/2)binom(k,3). The argument is universal in I; the threshold on n does not depend on which I or which target, nor is a simultaneous finite approximation over all targets needed. In particular P is nonempty if there is at least one eligible target (e.g. a sufficiently large donor itself).

As soon as k>432/b, this r_I(d) exceeds 8k^2; section 1 gives two disjoint proper comparisons in I at this same d. In fact the number of disjoint witnesses grows linearly with k. For every d in P and all sufficiently late donors, g_j(d)>=b/4 (uniformly because P is finite), giving at least one proper comparison and a linear-size disjoint family. This proves a universal hereditary same-palette certificate: all sufficiently large target blocks and all their subsets of size >=delta n contain an exact twelve-distinct trade at a discrepancy in P, and every sufficiently late donor supplies anchors for every d in P.

The coordinate-independence argument of section 2 now gives s-r<delta n for the span of ONLY exact twelve-distinct trades with discrepancies in P, over all fields and arbitrary V. No logarithmic or prime-size loss. The palette has size at most H-1=O_D(delta^-3). Constants in the lower block size may depend on D,delta and in the donor case on convergence of the finite palette.

## 5. Actual fixed external anchors and arbitrary many shells

Suppose now the donor sequence consists of disjoint rank blocks of ONE hypothetical infinite cubic B3 row, with common diameter coefficient D (e.g. consecutive dyadic rank blocks using the assumed cubic cap and a constant adjustment of D). Choose once and for all a sufficiently late donor B_* and, for each d in P, a proper comparison row u_d in that donor with u_d dot a=d. Its support has six sites. The union of the anchor supports has size <=6|P|, a fixed finite number. These anchors remain fixed for all other sufficiently large target blocks of the same row disjoint from B_*, including any arbitrarily distant shell. Any proper comparison c in a target with offset d in P gives the exact balanced trade c-u_d, on twelve distinct sites (six plus six in its two sign classes). This is a true integer equality, not a modular or continuum equality. Two such comparisons c,c' of the same d give the internal trade c-c'=(c-u_d)-(c'-u_d).

For ANY finite disjoint family of sufficiently large target blocks, form the global matrix of all these externally anchored trades, on target plus anchor coordinates. The internal trade subspace for each block lies in its row span. The block subspaces are supported on disjoint coordinate sets, so over every field the global rank is >=sum_j (1-delta)n_j. The number of blocks is arbitrary; the palette and anchor sites do not grow with it. After fixing any values of a mark on the anchor sites, the solution affine space of marks on the target sites preserving all these exact trades has dimension at most delta sum_j n_j (or is empty). For marks in F_p, there are at most p^(delta sum n_j) such assignments. In particular for each fixed p, mark assignments on finite cubic blocks preserving their internal exact six-vs-six equalities have zero normalized logarithmic cardinality asymptotically; this also follows directly from (2). All statements hold even for marks that are not site-injective. This is an all-shell constraint on exact high-order relations, beyond the previous one-block rational near-defect rank. It does not require a high-order representation basis theorem or preservation of any approximate equality.

The exact root remains open. Ordinary B3 does not forbid six-vs-six equalities. The true site coordinates and constant mark always solve the anchored system, and near-full rank leaves enough room for them. A random new digit lift need not preserve these anchored equalities, so the independent-digit entropy theorem does not conflict with this result. The remaining problem is to force an incompatible low-order equality, or exhibit a genuine infinite cubic counterexample. No deduction of a full solution from the rank estimates is made.

## Verification scope

The companion exact regression uses true integer B3 donors from the finite-field three-moment construction (no-carry encoding, checked triple uniqueness), explicit sparse and exhaustive small rows, checks overlap and incidence inequalities for the actual near comparisons, tests integer/matrix and modular ranks and the quotient-independent coordinate obstruction, and verifies (3) with exact integer products and explicit occupancy. Distinct finite donors used for cross-anchor tests need not form one B3 union; the proof of the common-parent conclusion is conditional on such a parent and is not inferred from those finite fixtures. The bounds (2)--(3) and palette compactness are written proofs, not pinned Lean verification.
