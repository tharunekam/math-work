# The exact collision count for translating old gaps by old sites

Let A be a B₃ set of integers. For each member d of a finite set G of positive differences, fix sites u_d,v_d in A satisfying v_d−u_d=d. Let T be any finite subset of A. For every lower endpoint z let k_z count the selected edges with u_d=z and v_d∈T. Write c=#{d∈G : u_d∈T}. Then

$$
  |(T+G)\setminus A|+c+\sum_z\binom{k_z}{2}=|T|\,|G|,
  \qquad
  (T+G)\cap A=\{v_d:d\in G,\ u_d\in T\}.
$$

In particular the complete integer sumset has size

$$
  |T+G|=|T|\,|G|-\sum_z\binom{k_z}{2}
         -\sum_v\max\{0,\ell_v-1\},
$$

where ℓ_v counts selected edges ending at v with lower endpoint in T. Both corrections can occur in a single window. The formula permits shared endpoints and repeated sites inside an equality of triple sums.

**Proof.** A B₃ set is Sidon by adding a common site to both pair sums. Hence x+d∈A with x∈T implies x+v_d=(x+d)+u_d. Since u_d≠v_d, pair uniqueness forces x=u_d and x+d=v_d. This proves the intersection formula and removes exactly c ordered incidences.

For a remaining incidence the signed representation x+v_d−u_d is proper. If two proper incidences give the same value, move the opposite lower endpoints across the equality. Multiset uniqueness for the resulting two positive triples and the fact that u_d equals neither x nor v_d force the two lower endpoints to agree. Cancelling those endpoints recovers the unordered positive pair. Equal order recovers the original incidence. The reversed order can give a different incidence exactly when both distinct positive sites are in T and both are selected upper endpoints of edges from their common lower site. Each of the binom(k_z,2) unordered pairs produces one such double value. Different choices give different integers, since the same uniqueness argument recovers z and the unordered pair. Subtracting one for each double value proves the first equality. Counting the distinct cancelled endpoints proves the total-size formula.

If T⊂[L,L+h] and G⊂[K,K+H], all proper outputs land in the integer interval J=[L+K,L+K+h+H] outside A. Therefore

$$
  |T|\,|G|-c-\sum_z\binom{k_z}{2}\le h+H+1-|A\cap J|.
$$

For nonnegative A and L+h≤K there are no double values. Indeed two different upper endpoints in T from the same lower endpoint have distinct positive differences, and as natural sites each upper endpoint is at least its difference. The assumed separation forces any upper endpoint in T to equal K, hence k_z≤1. For arbitrary relative positions each proper output has multiplicity at most two. This yields the respective factors one and two in the coarser bound with (|T|−1)|G| on the left. The general twofold phenomenon is witnessed by the set {0,1,4}, where the two marked positive sites can be 1 and 4 above the common lower site 0.

The formula has an inverse consequence. Write R for the number of proper outputs available in the common palette and put M=|T|, g=|G|. If M g−c−R≥η M g for some η>0 and g>0, at least one lower site z has k_z≥1+2ηM. Indeed, 2ηMg≤Σ_z k_z(k_z−1)≤(max_z k_z−1)Σ_z k_z, and Σ_z k_z≤g. Thus an excess over the one-incidence-per-value budget forces a single translate z+G to occupy at least 1+2ηM anchors, with z itself an original site. In particular a doubled packing constant near saturation imposes common lower endpoints, in addition to local counting density.

The exact identities also apply when T and the sites of origin are far apart in either direction. For example, if neither endpoint of any selected edge belongs to T, both corrections vanish and all |T||G| translates are different and lie outside A.

The signed-packing bounds and zero upper Banach density of positive gaps are proved on paper in `SignedSpectraBanachDensity.md`. The present identity supplies the exact overlap terms for an arbitrary chosen gap palette and distinguishes all translate collisions from collisions that actually hit A. The companion exhaustive checker verifies the two identities, exclusion of A, and both packing constants in 546,435 interval pairs on 4,091 distinct B₃ subsets of {0,…,22}. A second pass covers all 117,192 choices of anchor and gap subsets on the 543 tested B₃ rows through 14, including 7,614 configurations with simultaneous nonzero correction terms.

The full binomial identity is verified in Lean as `Erdos41.GapFlipBinomials.identity`. Its original set-theoretic specialization is `Erdos41.OriginalGapIdentity.identity`. The uniform real-density endpoint is `Erdos41.OriginalGapBanach.density`. Native checker receipts are stored under `receipts/original-gap-correction-kernel.json` and `receipts/original-positive-gap-banach-kernel.json`.
