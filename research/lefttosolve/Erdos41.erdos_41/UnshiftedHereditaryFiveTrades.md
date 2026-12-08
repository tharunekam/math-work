# Unshifted hereditary five-trades between actual early triples and late pairs

Written mathematics, not a pinned Lean result. This advances HighArityOldWordTransport.md in a different direction: no averaged external base z is required, six old slots occur at logarithmically many sublinear late ranks, and the relation on early triple labels is dense on EVERY sufficiently large adaptively weighted subfamily. Reusing an offset is allowed, but selected late records are distinct. This is a necessary property of a hypothetical bounded-cubic B3 parent, not a solution of Erdős 41.

## 1. Finite weighted hereditary inequality

Let A be an ordinary integer B3 set, X,Y disjoint finite nonempty subsets of A, and P=X+Y (one representation per label, by padding B3 down to B2). Put K=|X||Y| and m=min(|X|,|Y|). For u>0 let f(u) count records (x,y,x',y') in X*Y*X*Y with x!=x', y!=y', x+y-x'-y'=u. Let Delta_H be the set of actual positive native gaps of A not exceeding H; endpoints need not be in X or Y. For an arbitrary finite set T of integer labels of diameter at most H with nonnegative weights w_t, put S=sum_t w_t, Q=sum_t w_t^2, and L=diam(P)+H+1. Then

  2 sum_{s<t in T} w_s w_t f(t-s)
      >= K^2 S^2/L - [K+2(|X|+|Y|)|Delta_H|] Q.                 (1)

The result is valid with the actual short native gaps of X or Y instead of Delta_H, using the union of their short gap sets. It also holds for unbounded A, since only finitely many positive offsets through H occur.

Three exact facts underlie (1).

* At fixed u, each of the four role projections of the raw f(u) records is injective. For example if two high X roles agree, cancel them from equality of their offsets and apply B3. The disjointness of X and Y forces the two low X roles equal. The two Y multisets then agree; since neither record uses equal high and low Y sites, their remaining corresponding Y roles agree. All other projections are symmetric. In particular f(u)<=m. A site can occur at most twice, once per sign role in its own pool. A greedy vertex-disjoint matching of records has size at least f(u)/5: one selected record erases itself and at most four others. Fix such a matching R(u) for every u, independently of T and its weights.
* If u is a nonzero native gap x0-y0 of A, f(u)=0. Otherwise x+y+y0=x'+y'+x0 is an equal triple with four distinct sites x,y,x',y'. The left x,y must occur on the right, but neither equals x' or y', and the single x0 cannot match both. This remains true even when the gap endpoints overlap one of the four sites.
* The number g(u) of nonproper comparisons (one common pair-sum site) at u>0 is at most |X|+|Y| and vanishes unless u is a native gap. Indeed in each of X,Y there is at most one ordered pair with prescribed positive difference, by the Sidon property. After fixing it the shared site ranges over the other pool.

For proof of (1) let C(v)=sum_{p in P,t in T:p+t=v} w_t. The number of occupied integer positions is at most L. The exact weighted identity is

  sum_v C(v)^2 = K Q + 2 sum_{s<t} w_s w_t (f(t-s)+g(t-s)).

For a prescribed shift u the weighted overlap sum_{s,s+u in T} w_s w_{s+u} <= Q by Cauchy-Schwarz, extending w by zero. Thus the g contribution is bounded by (|X|+|Y|)|Delta_H| Q. Also sum_v C(v)^2 >= (K S)^2/L, proving (1). No finite donor asymptotics, averaging shift, independence of T from the row, or uniformity of the weights is assumed.

## 2. One hereditary graph for the whole late band

Suppose A is an infinite ordinary B3 set of positive integers with a_i <= D i^3, indexing from 1. Fix 0<epsilon<1/6 and R>=4 an integer. For every large integer H use disjoint rank blocks [M,2M) with M=R^j in [H^(2/3+epsilon), H^(1-epsilon)]. Let M_min, M_max be the extreme block sizes and k their number, so k is comparable to log H. In each block split the M sites into X_j,Y_j of nearly equal sizes.

There are constants C_D, eta_D>0 (eta_D may be decreased throughout), such that one graph G on [1,H] has the following simultaneous properties:

* For every edge (s,t), s<t, at least eta_D k blocks have a matching of at least eta_D M_j actual four-site records of positive offset t-s. Fix these record matchings in advance. Native gaps of A are never edges.
* For every nonnegative real weight function w on [1,H] with effective cardinality S^2/Q >= C_D M_max (Q>0), the weighted edge sum of G is >= eta_D S^2. In particular G induces at least eta_D |T|^2 edges on every subset T of size >=C_D M_max, including subsets chosen after seeing all late blocks. Thus no such subfamily of early labels can avoid popular unshifted trades.

Proof: |Delta_H|=O_D(H^(2/3)) by the exact proper signed-triple packing: for each gap x-y use its unique x>y; for each a in A cap [1,H] with a!=y, a+x-y is in [1,2H]. The negative site is fixed by equality of proper signed labels (move negatives and apply B3), and the positive pair is fixed up to exchange. Hence |Delta_H|(|A cap [1,H]|-1)<=4H; the cubic cap gives the stated bound.

In a block M, K>=M^2/8 for M>=2, L<= (16D+2)M^3, and K<=M^2. The bracket in (1) is O_D(M^2+M H^(2/3))=O_D(M^2) in this band. If S^2/Q>=C_D M, choose C_D large enough that (1) implies sum_{s<t} w_s w_t f_j(t-s)>=c_D M S^2 for a constant c_D>0. The upper bound f_j<=M implies that offsets with f_j>=c_D M/2 account for total weighted pair mass at least a constant times S^2: the other pairs contribute <= c_D M S^2/4, since sum_{s<t}w_s w_t<=S^2/2. For each popular offset, the fixed matching R_j has size >=c_D M/10. This argument is simultaneous for all w of sufficient effective size.

Define G to join a pair if its offset is popular in at least a fixed sufficiently small positive fraction of the k blocks. Sum the preceding weighted pair masses over all blocks. The non-G pairs account for at most half the guaranteed total if that fraction is chosen small enough. The contribution of any G pair is bounded above by k times its weight product. Divide by k. Decreasing eta_D accommodates both the edge count and matching sizes, proving the assertions. All constants are fixed once D is fixed; no uniform lower bound on them as D tends to infinity is claimed.

## 3. Old words: nearly perfect adaptive-colour matching with actual ten-site trades

Choose three disjoint comparable early pools P_1,P_2,P_3 partitioning A cap [1,floor(H/4)] up to bounded rounding. Their sizes are comparable to H^(1/3), by the cubic cap and elementary B3 triple counting. Their genuine rainbow triple labels T0 have unique representations, all in [1,H]. In particular |T0| is comparable to H, and the old pools are disjoint from all late blocks for large H. (The old site count is O(H^(1/3)), while M_min>=H^(2/3+epsilon).)

For ANY subset V of T0 and ANY partition of V into q nonempty classes chosen adaptively from the entire row, there is one matching of early labels within classes leaving at most C'_D q M_max unmatched labels. Every matched pair consists of completely disjoint old triple words, and every pair admits actual unshifted ten-distinct-site equalities in at least eta_D k late blocks:

  (old triple with sum s) + x+y = (old triple with sum t) + x'+y',

where s<t and x+y-x'-y'=t-s. The selected late records can be assigned simultaneously for all the pairs and all their good blocks, subject to:
(i) within each block distinct pairs have distinct late records, including pairs with the same offset;
(ii) pairs whose old six-site sets intersect have disjoint late records within that block;
(iii) every late site in block M is used at most ceil(C''_D H/M) times.
Any additional graph of prohibited pair edges on old labels of maximum degree o(M_min), and any extra prescribed forbidden-reuse graph on the matched pairs of maximum degree o(M_min), may be imposed. In particular q=o(H/M_max) gives a nearly perfect matching of the ENTIRE early rainbow triple set, even for an adaptively growing alphabet of colours. Each edge is a five-against-five equality; no arbitrary translation is involved.

To prove this, first remove from G all edges whose two old triple representations share a site. Each vertex is incident to at most sum_i product_{j!=i}|P_j|=O_D(H^(2/3)) such edges. Remove the additional prescribed prohibited edges as well. On any induced old subset of size t>=C_D M_max, the removed edges are o(t^2). The remaining graph still has >=eta_D t^2/2 edges after increasing the threshold constant, for all sufficiently large H.

Set B=floor(eta_D M_min/32), positive for large H. Greedily match within each colour class using edges of the remaining graph, requiring each integer offset be used at most B times in the whole matching across all classes. At any point there are at most H/B saturated offsets because at most H labels are available in total. Each offset has at most t edges in a t-vertex subset, so saturated offsets exclude at most H t/B edges. For t>=C_D M_max the ratio to t^2 tends to zero, since H/(M_min M_max)<=H/M_min^2 tends to zero. As long as a class has at least C_D M_max unmatched labels an admissible edge exists. Repeat through all classes; the saturation budget was global, so the total unmatched bound follows.

Now work independently in each actual late block M, processing the matched pairs for which this block is good. For each current pair there is a fixed vertex-disjoint candidate matching of size >=eta_D M. Forbid the at most B previously selected candidate records at the same offset. Each old site occurs in at most O_D(H^(2/3)) rainbow labels, and every label is matched at most once, so a current six-site old set intersects the old sets of at most O_D(H^(2/3)) other matched pairs. Forbid the late sites used by these previously processed neighbours and the additional prescribed forbidden-reuse neighbours. This spoils o(M_min) candidates, since one forbidden late site spoils at most one member of the candidate matching. Finally forbid any late site with current load >=L0=ceil(32 H/(eta_D M)). At most 4H/L0<=eta_D M/8 sites are saturated. The three losses together are less than the candidate count for large H, allowing greedy completion. Distinct offsets cannot have identical records, while the cap and exclusion at each same offset enforce distinctness there. All other disjointness and load requirements follow. Old and late pools are physically disjoint, hence every selected equality has ten distinct sites. Different blocks automatically have disjoint late witnesses.

A further consequence is a single clique of at least c_(D,epsilon) log H early triple labels, with pairwise disjoint old triples, whose EVERY edge has actual unshifted five-trades in at least eta_D k late blocks. To obtain it, use the hereditary induced-density estimate after removal of old-sharing edges. While the current candidate subset has size >=C_D M_max, choose a vertex of degree at least a fixed positive fraction of its size and restrict to that neighbourhood. Starting with |T0| comparable to H and M_max<=H^(1-epsilon), this permits c_(D,epsilon) log H steps. For these O(log^2 H) edges, the late witnesses can be made mutually site-disjoint within each block, since each candidate matching has polynomial size and only O(log^2 H) previously used sites are forbidden. The sets of good blocks can differ by edge; we do not claim a common intersection of good blocks for all edges.

## 4. Why this is still not the unrestricted theorem

Even the abstract unshifted graph condition and simultaneous matching/clique are compatible with genuine finite B3. In a free abelian group choose independent old sites and, for each pair of disjoint old rainbow triples with s<t and each of arbitrarily many prescribed late records, private independent sites x,y,x'. Set y'=x+y-x'-(t-s). Each dependent y' forces its three private independent coordinates in any integer linear relation. A nontrivial equal triple uses at most six absolute coefficient units. Two or more nonzero y' coefficients require at least eight units, already impossible. Exactly one requires at least four late units plus the six distinct old coordinates, also impossible. With no dependent coordinate, independence suffices. Embed in positive integers using successive powers of a base larger than all possible short-relation coefficients times two plus one, placing the highest private coordinate in x or y so y'>0. Dominance of the highest differing digit excludes new triple collisions.

Thus all pairs of disjoint old words may have arbitrary numbers of actual disjoint late records in every finite block, even with colour assignments. Such sparse constructions have no uniform cubic physical price and do not satisfy the critical simultaneous physical scales of the theorem. The outstanding problem is an additional incompatibility using actual physical height at all H, or a genuine infinite bounded-cubic construction. In particular the matching does not itself generate any three-against-three equality. It does not prove global equivalence of weak B3 and ordinary B3, nor any new scalar bound for the root.

## Verification

The exact BigInt checker verify_unshifted_hereditary_five_trades.js (immutable commit d7eda24352ddcbc3c5ef173eb99970cbf02f0286, blob d2734a210d84f7fa16c44d191e1fb6c2457439c4) was executed before publication and independently fetched and rerun. It verifies the raw role injectivity, native gap exclusion, matching fraction, weighted convolution identity, Cauchy and shared contribution bound, and threshold estimate on actual finite B3 field donors and planted positive integer five-trade families. 429057 actual ordinary triples, 767144 raw proper comparisons, 3068576 role checks, 629950 offset matchings, 99 weighted cases with 226619 weighted label pairs, 12 exact dense-interval cases and 9 positive hereditary lower residuals were checked. Three planted blocks with 15 actual ten-distinct-site trades exercise 12 repeated-offset assignments, 21 positive reuse rejections and 15 old-sharing checks. The asymptotic hereditary density, greedy matching through arbitrary growing colour partitions, and clique extraction are written proofs rather than exhaustive tests at critical scales. Local pinned Lean was unavailable; no kernel result is claimed.
