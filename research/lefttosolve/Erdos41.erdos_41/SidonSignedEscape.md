# Cubic Sidon countermodel with signed escape and logarithmic multiplicities

This supplies the written proof missing from the earlier signed-escape test checkpoint, and adds a sharper bound for positive triple sums. It is a countermodel to weakened necessary conditions, NOT a B3 counterexample or a kernel-checked theorem.

There exists an infinite integer Sidon sequence A=(a_n), starting at 1,2,4, with a_n comparable to n^3, consecutive gaps at least n^2/2, infinitely many cubic-size jumps, and simultaneously:
1. Every proper signed triple a_i+a_j-a_k (i<=j, k different from i,j) with largest index n>=4 has absolute value >n.
2. For every integer t the number of such unordered-positive signed representations is O(log(2+|t|)); in particular their count in [-H,H] is O(H log(2+H)).
3. For every positive integer t the number of unordered positive three-term representations (including repetitions) is O(log(3+t)/log log(16+t)).
4. Every translated positive difference interval of length H>=1 contains O(H^(2/3)) representing pairs, uniformly in the location.

## Conditional random construction
Use the windows of SidonCountermodel.md with M=100: g(n)=n^3+sum_{2^r<=n}8^r, I_n=[M g(n),M(g(n)+n^2)] intersect Z. For n>=4 choose uniformly among points x in I_n preserving Sidon uniqueness and satisfying |x-a_i-a_j|>n for every old unordered pair, repetitions allowed. The fixed seed is Sidon but not B3, since 1+1+4=2+2+2.

The windows are ordered, have successive separation >=2M i^2, and lie below 4M n^3. Any possible old largest positive vertex a_i in a forbidden relation x=a_i+a_j-a_k or |x-a_i-a_j|<=n satisfies a_i >= (M n^3-n)/2; it is not one of the seed vertices. The upper window bound implies i>=n/3, because 4M(n/3)^3 < (M n^3-n)/2 for n>=4. For fixed j,k the possible a_i for the first relation lie in an interval of length M n^2; their spacing is at least 2M n^2/9. There are at most 5 (in particular <=8), giving at most 8n^2 forbidden points. For fixed j in the second relation the a_i lie in an interval of length M n^2+2n, with the same spacing, so at most 6 are possible. Each forbids at most 2n+1 integers. Thus at most 6(n-1)(2n+1)<=30n^2 points are forbidden by the second relation. The two budgets leave at least 62n^2 available points, for every history. The standard Sidon extension test suffices: the only possible new pair collision involving x has exactly one occurrence of x on one side after cancellation, since x exceeds all old entries. Proper signed triples with newest negative index satisfy (1) by construction. With newest positive index the signed label is at least a_n-a_(n-1)+1>n (including when the positive index is repeated). The window spacing, cubic price oscillation and jumps follow exactly from the same g(n) in SidonCountermodel.md.

With B sufficiently large define w(x)=B(1+x)^(-2/3) on positive integers. For any finite vertex set V,
    Pr(V subset A) <= product_{x in V} w(x).
Points from the same random window cannot both occur; for distinct windows condition in order, using the bound 1/(62n^2) on each conditional inclusion probability and x<=4Mn^3. Choose B large enough to cover the deterministic seed. The proof of uniform translated difference packing in SidonCountermodel.md only uses this inclusion domination, deterministic spacing and Sidon uniqueness, so it applies without alteration and gives (4).

## Signed multiplicity (prior uncommitted mathematical checkpoint)
At a fixed signed label t a vertex occurs positively in at most one proper representation: after removing that positive vertex the equation determines a nonzero ordered difference, unique by Sidon. It occurs negatively in at most one, since the remaining unordered pair sum is unique. Thus the hypergraph of representations has maximum degree two, with edges of size two or three. A greedy matching of r disjoint edges exists whenever there are at least 4r representations: each selection removes at most itself and one other edge per vertex. A representation involving any nonseed vertex has maximum index <|t| by (1), hence every vertex is at most L=4M(1+|t|)^3 (also covers the seed).

For positive s, the elementary convolution bound
    sum_{x+y=s, x,y>=1} w(x)w(y) <= C(1+s)^(-1/3)
follows by splitting at s/2 and summing x^(-2/3). Distinct-vertex signed records have total vertex-product weight at most
    C sum_{1<=z<=L, z+t>=2} (1+z)^(-2/3)(1+z+t)^(-1/3).
For z>2|t|+2 this is O(sum_{z<=L}1/z)=O(log(2+|t|)). For the remaining z, if t>=0 the bound by O(1/z) suffices; if t<0, put T=|t| and s=z-T, so z>=T and 1<=s<=T+2. The sum there is O((1+T)^(-2/3) sum_{s<=T+2}(1+s)^(-1/3))=O(1). Repeated-positive records 2x-z=t have total weight at most ||w||_2^2 by Cauchy-Schwarz, because x->2x-t is injective. Consequently the full weighted mass mu_t is at most C log(2+|t|).

The probability of a disjoint matching of r records is at most mu_t^r/r!: sum over unordered r-tuples of pairwise vertex-disjoint edges, apply joint inclusion domination, then upper bound by all ordered r-tuples divided by r!. With r=ceil(K log(2+|t|)), the inequality r! >= (r/e)^r gives a summable upper bound in t for sufficiently large fixed K. Borel-Cantelli implies the claimed O(log(2+|t|)) simultaneously for all t, enlarging the almost-sure finite constant for the finitely many exceptions, which have finite multiplicity by (1). Summing over [-H,H] establishes the centered window bound with logarithmic loss. No linear signed capacity is asserted.

## New sharper positive multiplicity bound
Two different unordered positive triple representations of the same t cannot share ANY vertex, including repeated vertices, since canceling one common occurrence leaves two different unordered pairs of the same sum. This is impossible in a Sidon set. Hence all representations of a fixed positive t are already vertex-disjoint, without a greedy extraction loss.

Their total weight is uniformly bounded, not logarithmic. The all-distinct contribution is bounded by the ordered triple convolution:
    sum_{x+y+z=t} w(x)w(y)w(z)
    <= C sum_{1<=z<t} (1+z)^(-2/3)(1+t-z)^(-1/3) <= C'.
Split at t/2: on the lower half use (1+t-z)^(-1/3) <= C t^(-1/3) and sum z^(-2/3); on the upper half use (1+z)^(-2/3) <= C t^(-2/3) and sum (1+t-z)^(-1/3). The repeated-vertex contributions 2x+y=t (x!=y) are bounded by ||w||_2^2, again by injectivity and Cauchy-Schwarz. There is at most one all-equal triple, contributing at most B. Thus mu_t^+<=C'' independent of t. The matching argument now gives
    Pr(number of positive representations of t >= r) <= (C'')^r/r!.
For r=ceil(K log(3+t)/log log(16+t)), log(r/(e C''))=(1-o(1))log log t, so the bound is summable in positive t for K>2. Borel-Cantelli establishes (3) simultaneously for every t, absorbing finite exceptions. All properties hold together almost surely.

## Exact finite regression and limitations
Existing verify_sidon_signed_escape.js (commit 1ff8a9417419ad3652e1d5fa5f8d505bd0e8e85c) tests the deterministic construction budgets and direct signed escape. Additional regression in this run used 10 length-64 rows, seed 0x41fa88 and the same exact candidate rejection method, testing all 457600 unordered positive triples and 1290240 proper signed records. There were 179 multiply represented positive labels and 1431 multiply represented signed labels (counted per row); maximum multiplicities 2 and 3. All positive representation families were pairwise vertex-disjoint, all signed families had each vertex at most once in each orientation, and all proper nonseed records passed escape. These finite checks are only sanity tests of exact combinatorial inputs, not verification of asymptotic probabilistic analysis.

This construction has planted B3 failure; even the new positive multiplicity bound grows, and the signed count still has a logarithmic loss. It cannot settle the open Erdős 41 root. It does show that the combination of cubic price, uniform translated difference sparsity, signed-label local finiteness, logarithmic signed-label multiplicity and sublogarithmic positive-label multiplicity is insufficient for a contradiction. No formal certificate, new finite enumeration or upstream filing is claimed.
