# Odd-order anchor packing and global rank moments for all B_h rows

For an ordinary nonempty B_h set A of nonnegative integers, h≥2, let G(H) count all positive site gaps of size at most H and M(L) be its maximum population in a translated integer interval of diameter L. All statements apply equally to finite and infinite sets. B_h implies B₂ by padding and cancellation, so positive gaps have unique representing pairs and G(H)≤H.

**Odd orders.** If h=2r+1 with r≥1, then

    M(L) G(H)^r ≤ 2^(r+1) (r+1)! r! [L+2rH+1−M(L)].       (1)

Choose M=M(L) anchors F in [u,u+L]. Color every endpoint of a short edge and every anchor independently positive or negative with probability one half each. For each edge crossing the two classes orient it from its negative to its positive endpoint, and let E be the number of these edges. For each positive anchor z, choose r ordered crossing edges with replacement. Emit the label z+Σ_(j=1)^r(head_j−tail_j). Its positive and negative terms are in disjoint classes. Equality of two such labels cross-adds to an equality of (2r+1)-sums of old sites. The B_h property and the disjoint color classes recover the multisets of all positive and all negative terms separately. The possible choices of distinguished anchor, ordered heads and ordered tails give at most (r+1)!r! inputs per label, even with repeated terms. The label is outside A: if it equals a site x then equality of (r+1)-sums forces every negative-colored tail to occur in the all-positive multiset of heads and anchor, which is impossible. All labels lie in [u−rH,u+L+rH], hence at most L+2rH+1−M positions are available.

Condition on a specified anchor being positive. Each short edge crosses with probability exactly 1/2, including all edges incident to this anchor. Jensen therefore gives E[E^r | z positive]≥(G(H)/2)^r. Sum over anchors and average the preceding deterministic label allocation to prove (1). Only finitely many vertices need to be colored.

**Even orders.** For h=2r use the established random bipartition difference-palette method from [HigherOrderDifferencePalettes.md](HigherOrderDifferencePalettes.md), with no anchor. Emitting sums of r ordered oriented crossing gaps gives a nonzero label in [−rH,rH]. Disjoint color classes and B_(2r) again recover both multisets. Thus

    G(H)^r ≤ 2^r (r!)² (2rH).                               (2)

The same proof also works in general integer difference palettes with the range replaced by their corresponding sumset; (2) uses only the short centered range.

**All-order allocation.** Let d_i(H) count the later sites at distance at most H from site i. Then for each h≥2,

    Σ_i d_i(H)^(h−1) ≤ C_h H.                               (3)

One may take C_(2r)=r·4^r(r!)² and C_(2r+1)=(2r+1)·4^r(r+1)!r!. At orders 2 and 3, positive difference uniqueness and [the exact two-orientation bound](GlobalShortRankSpanAllocation.md) give the smaller constants 1 and 3. For (3), set m=M(H)−1=max_i d_i(H). The densest H-window contributes at least m(m+1)/2 different short pairs, so m²≤2G(H). Also Σ_i d_i(H)=G(H). In the even case Σ_i d_i^(2r−1)≤m^(2r−2) G≤2^(r−1)G^r. In the odd case Σ_i d_i^(2r)≤m^(2r−1)G≤2^(r−1)mG^r. Substitute (2) or (1) at L=H. Identical estimates hold for counts of earlier points.

The number of ranks beginning some interval with a_(i+s)−a_i≤C s^h at any length 1≤s≤K is at most 2^(h+1) C_h C K. To see this group lengths m≤s<2m at powers of two; each such start has at least m neighbors at width C(2m)^h. Sum (3) over those dyadic m. The same bound applies to ending ranks. For sites anywhere in these intervals use both directions and the bound (d_i⁺+d_i⁻)^(h−1)≤2^(h−2)((d_i⁺)^(h−1)+(d_i⁻)^(h−1)), yielding 2^(2h) C_h C K affected ranks. Consequently on every dyadic rank shell the fraction of sites lying anywhere in a price-C interval of any size o(i) tends to zero, uniformly in changing rows, with no global power cap.

**Critical reciprocal energy.** With w_ij=(j−i)^(h−1)−(j−i−1)^(h−1), the threshold weight Σ_(d_ij≤x) w_ij telescopes to Σ_i d_i(x)^(h−1). Thus on [L,H] the complete finite reciprocal budget (1) of [RankPairReciprocalEnergy.md](RankPairReciprocalEnergy.md) holds with C_h in place of 3. Every n-site row has Σ_(i<j) w_ij/(a_j−a_i)=O_h(1+log n), independent of physical diameter. For G_h(r,t)=(a_floor(r)−a_floor(tr))/r^h, the moving-rank conclusion is

    ∫₀¹ (1−t)^(h−2) E[1/G_h(r,t) |t] dt ≤ h C_h/(h−1).

Indeed dr dt/r times the unclipped integrand becomes (r−u)^(h−2)dr du/(a_floor(r)−a_floor(u)) under u=tr. On interior t ranges the lattice weight w_ij is (h−1)(j−i)^(h−2)(1+o(1)) even for changing rows, and the logarithmic range of physical cutoffs is h log(V/U)+O(1). The finite truncation proof is unchanged, including treatment of infinite limiting spans.

The [native audit](verify_all_order_gap_allocation.js) and [receipt](receipts/all-order-gap-allocation.json) check both parity bounds and the rank moments over all zero-anchored B_h rows in the listed ranges, for every h from 2 through 7. The new odd-order argument and rank consequences are mathematical proofs; they are not claimed as Lean-verified.
