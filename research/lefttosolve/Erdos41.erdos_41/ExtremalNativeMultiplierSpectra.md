# Sharp maximal native multiplier spectra on moving arithmetic grids

Let A be any ordinary integer B₃ set, with repetitions permitted in three-sums. Write D for its positive differences. For arbitrary integers K,d≥1 put S={1≤j≤K:jd∈D}. All thresholds below are uniform in d and A, including finite A.

For all sufficiently large K one has |S|≤ceil(K/2), and every spectrum at equality is listed below. Write L=floor(K/2), U=[L+1,K]∩ℤ. In either parity all the odds in [1,K] give one possibility. The other possibilities are S=(U∖2T)∪T, where 2T={2t:t∈T}.

| K | possible T |
|---|---|
| even | ∅, {L}, {L−1}, {L−1,L} |
| odd | ∅, {L} |

Every list entry is attained by an actual integer B₃ set, at every sufficiently large K and every prescribed integer d. The set A may vary here. A single infinite ordinary B₃ set can also realize any prescribed sequence of these profiles along appropriately chosen growing d and K, as explained at the end.

More generally, for fixed β>2/5 and K→∞, |S|≥βK forces S to be entirely odd or min S≥(3β−1−o(1))K. The error is uniform in the rows and step sizes. For |S|≥23K/50 and large K write u=ceil(K/2)−|S|. In the latter case S=(U∖(2T∪W))∪T with T⊂[L−4u−5,L], W⊂U∖2T and |W|=u. The first assertion implies the half bound without the classification by testing only rows with |S|≥K/2. The thresholds furnished by the arithmetic removal lemma are qualitative.

## Local rigidity of one multiplier

Every nonzero gap has unique old endpoints because B₃ implies Sidon. Whenever jd,kd,(j+k)d are native, the two positive edges for the addends must concatenate to the unique positive edge for their sum. This follows from the equality b+e+v=a+c+w when (b−a)+(e−c)=w−v, using B₃ to identify the multisets. Equivalently the two positive edges and the reversed sum edge form a balanced three-edge directed graph without loops, hence a directed cycle. In particular no multiplier j and its double can both belong to S.

An interval of h sites in any arithmetic progression of step d contains at most (18h)^(1/3) points of A. In quotient coordinates all its unordered triples have distinct sums taking at most 3h values, hence at least n³/6 such sums for n old sites. For a fixed j∈S, as an addend in k+j∈S with k in a specified interval of h consecutive indices, the other edge must end at the lower endpoint of j or start at its upper endpoint. There are at most 2(18h)^(1/3) choices of k. As a sum j=k+l its internal division point lies on a prescribed d-progression of length at most K+1, giving at most 2(18(K+1))^(1/3) ordered splits. Thus S has O(K^(4/3)) Schur triples and every native multiplier has o(K) links in either role, uniformly in d,A.

## Removing the sparse Schur relations

The integer Schur removal lemma of Green gives S=B∪C where B is sum-free and |C|=o(K). The structure theorem for large sum-free subsets of [1,K] says that B has size ≤2K/5+1, consists entirely of odd numbers, or has min B≥|B|. These two results appear as Theorem 2.2 and Lemma 2.3 in Balogh, Liu, Sharifzadeh and Treglown, The number of maximal sum-free subsets of integers. [Paper](https://web.mat.bham.ac.uk/~tregloac/sumfreeFINAL.pdf)

If |S|≥βK with β>2/5, the small case is ruled out. In the odd case at most (1/2−β+o(1))K odds are missing from S. For an even e∈S, either odd candidates x and x+e in [1,K] supply at least (K−e)/2−1 pairs, or odd candidates x,e−x supply at least e/2−1 ordered pairs. The larger count is ≥K/4−1. Removing missing odds loses at most two pairs per missing odd in either test. The remaining count is at least (2β−3/4−o(1))K, impossible by the one-edge bounds. Thus S is entirely odd.

In the remaining case B⊂J=[(β−o(1))K,K], with |J∖B|≤(1−2β+o(1))K. For any j∈S there are at least (1−β−o(1))K−j−2|J∖B| pairs k,k+j∈B. The addend bound is o(K), proving j≥(3β−1−o(1))K. The asymptotic uses the removal lemma only for sets of O(K^(4/3)) triples, so the o(1) here depends on K and β alone.

Taking β=23/50 in particular gives min S>K/3 in the nonodd case for all large K. Every selected lower-half index t then has 2t∈U absent. With T=S∖U one obtains |S|≤|U|, and U∖S=2T disjointly union a further u labels W. The odd case also has |S|≤ceil(K/2); when |S|<23K/50 the bound is immediate.

If T is nonempty let m=min S=L−h. Then 3h<L since m>K/3. In any residue class modulo d the old vertices are spaced at least md apart. Indeed a smaller positive difference in that class would give a member of S below m. The h candidates y=L+1,…,L+h have no collisions with 2T, since 2m>L+h. Of their increments y+m at least floor(h/2) are odd, hence escape 2T. At most 2u candidates are lost to W at either end. Every surviving pair is a true Schur link of the native m-edge. In this interval of width <m at most one old endpoint can supply an edge of length yd immediately preceding the m-edge, and at most one can follow it. Thus floor(h/2)−2u≤2, or h≤4u+5 as claimed.

## The exact boundary at equality

At u=0, h≤5. Write possible lower additions as L−j for j in a subset of {0,…,5}. Every addend in a Schur relation from S lies in [L−5,L+6], since the other addend is ≥L−5. An output z≤K has at most one unordered decomposition into two native addends: each decomposition requires an old division point on the unique edge for z, and two different such points would cut it into three intervals each of length ≥md, whereas 3m>K.

Each near-L multiplier occurs in at most one unordered pair of addends whose sum belongs to S, for all sufficiently large K at equality. Suppose a fixed near-L edge for a occurs in two pairs with different lengths b,c in [L−5,L+6]. The two other directed edges must attach to opposite ends since two potential neighbors on the same side would differ by at most 11d<md. The resulting ordered chain makes g=a+b+c a true native multiplier, though g can exceed K. It is between 3L−15 and 3L+18. There are at least L/2−20 unordered pairs of distinct elements of U summing to g (one may lose a further constant at an endpoint). All but at most 6 of the elements of U belong to S. For large L there are consequently arbitrarily many native splits of g. The unique edge of length gd has at most floor(g/m) internal old sites in its residue class by the minimum-spacing bound. This is <4 for large L, a contradiction. Thus near-L pairs form a matching with all their sums distinct.

The finite calculation now has 64 boundary masks in each parity. For each T-offset mask E⊂{0,…,5}, the potential addends are L+x with x∈(−E)∪{1,…,6}. Keep an edge x<y when x+y≤K−2L and x+y∉−2E. Such edges give all the Schur pairs, since their near-2L outputs are in U precisely when not among the doubles removed. Keep only masks where edges have distinct endpoints and distinct sums. In even K the remaining offset masks are ∅,{0},{1},{0,1}; in odd K they are ∅,{0}. This complete constant-size computation and ordinary integer realizations for both parities are checked in checkers/verify_extremal_multiplier_spectra.js at e7a070c4dafe1bd3727dfbc1f99c6b8b7be6b7d6. For each surviving pattern there is at most one Schur relation.

## Realizing every surviving profile

For a sum-free spectrum use one independent high marker Y_k and the pair Y_k,Y_k+kd for every k∈S. For an admissible spectrum with one Schur relation a+b=c, realize these three gaps together on one marked triple P={0,a,a+b}, scaled by d, and use independently marked pairs for the other labels. Finite markers can be integer powers of a sufficiently large radix, with the low coordinates below the first marker; base comparison forces the same number of terms at each marker on both sides of a triple equality. The bracket containing P gives an ordinary B₃ set because a≠b are both within 6 of L and a+b>3 gcd(a,b) for large L.

Here is the full mixed-marker check. If the two sides use three distinct markers, an uncancelled equality would give two positive native gap labels summing to a third, or equality of two labels attached to different markers. Every label occurs in one marker only, and the unique possible Schur relation lies entirely inside P. If two sites occur at one pair-marker and one at another, any nonzero two-term difference at that first marker equals its single gap or twice that gap. A gap is unique and its double is forbidden globally in S. If two sites occur instead at P and one at a pair-marker, the positive differences of 2P (the pair-sum set) belong to
    {a,b,|a−b|,a+b,2a,2b,2(a+b),2a+b,a+2b}.
The first, second and fourth belong only to P; the third is smaller than min S, the doubled terms are absent or exceed K, and the last two exceed K. No other pair-marker label collides. Cases with all terms at one marker hold by construction. Markers can be placed far enough apart that no cross-marker positive difference is ≤Kd. The native spectrum on the prescribed finite grid is then exactly S.

One can place these profiles successively in the same infinite B₃ sequence. Having fixed a prefix and the earlier grids, choose the next d greater than their maximum physical extent and more than three times the old prefix diameter. The next finite components have low differences multiple of d, all previous finite differences of up to three equally many old entries have absolute value <d. Place the new count markers so far from each other and the earlier prefix that any three-term equality preserves the count in each new component, and no cross difference appears on an earlier grid. The remaining old and new difference sums then vanish separately. This proves the ordinary B₃ property by the finite construction and the prefix assumption. On the new grid every old positive difference is smaller than d, and every earlier grid is protected. All desired endpoint profiles occur, with no all-rank growth claim.