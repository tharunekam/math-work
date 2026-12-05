# Repeated primitive three-point patterns in the positive difference set

Let A be a set of distinct nonnegative integers with unique three-term multiset sums, allowing repetitions. Write D = (A−A) ∖ {0}. Each d in D has a unique ordered representation d = a−b, by the Sidon property. A shift in D is called an old difference in this note.

## Exact local structure

**1.** For two different vertices a−b and c−e of D, their difference is old if and only if a=c or b=e. Indeed, if c−e−a+b=p−q, then c+b+q=e+a+p as multisets. If neither c=a nor b=e, then c must equal p (c≠e), and b=e or b=a follows after cancellation, an impossibility. Conversely a common positive endpoint or a common negative endpoint gives an old difference. In particular for d=p−q∈D the pairs x,x+d in D are exactly
$$
(q-z,p-z),\qquad (z-p,z-q),\qquad z\in A\setminus\{p,q\}.
$$
These two lists are disjoint. No three consecutive terms of a progression of step d lie in D. Equating a possible second coordinate above to a possible first coordinate either contradicts uniqueness of the representation of d or gives z+w=2p or z+w=2q, contrary to the Sidon property and the endpoint exclusions.

**2.** Fix t∉D∪{0}. Form a graph on V(t)={v∈D : t−v∈D}, joining unequal vertices whose difference is old. Write v=a−b and t−v=c−e, and form the two multisets P={a,c}, N={b,e}. Their supports are disjoint, since cancellation would make t old or zero. Each connected component consists exactly of the directed differences p−n in supp(P)×supp(N), with two differences adjacent precisely when they share their positive or negative endpoint. Thus every component is a single vertex, a single edge, or a square. In particular there are at most two old d for which v+d and t−v−d both belong to D.

To see that no edges leave a rectangle, suppose a neighbor has the form a−b′. Its increment from v is b−b′. The complementary difference c−e must decrease by b−b′. Part 1 says it changes either its negative endpoint, in which case uniqueness forces b′=e and the new negative endpoint to be b, or its positive endpoint, in which case uniqueness forces c=b, contrary to disjoint supports. The case of a fixed negative endpoint is symmetric. Every rectangle corner exists by taking the other two entries for its complementary difference. All the corners are connected.

**3.** Let S={0,u,v}, 0<u<v. If some but not all of u,v,v−u are old, there are at most four integers x with x+S⊂D. Choose an old edge and an incident nonold edge of this triangle. Translating the reference corner and, if needed, orienting the old edge gives offsets 0,d,e with d=p−q old and e nonold. In the first list of part 1, x=q−z, and x+e=a−b implies z+a−b=q+e. The right side is outside A because e is nonold. Hence b is distinct from z and a. The same integer has at most one representation by an unordered positive pair and a disjoint negative vertex. Indeed, comparing two such representations by the three-sum property pins the negative vertex and then the positive pair. Thus there are at most two choices for z. The second list x=z−p gives z+b−a=p−e, with at most two further choices. If all three shifts are old, the three directed edges instead share one common positive endpoint or one common negative endpoint, by part 1. Three pairwise adjacent distinct squares of a row-column array must lie in one row or one column.

## A multiscale consequence of a hypothetical positive lower cubic density

Suppose |A∩[0,M]|≥c M^(1/3) for all sufficiently large M. There are constants c₁>0 and H₀ depending on that lower bound such that the following holds for every integer H≥H₀. There exist 0<u<v≤H, all three of u,v,v−u outside D, and at least c₁ log H different x>0 with x+v≤H², with these properties:

* Each x,x+u,x+v is a difference of two vertices of A∩[0,H²].
* The six vertices within each occurrence are distinct, and any two chosen occurrences have disjoint vertex sets.
* The positive endpoint of each directed difference has even rank in A, and the negative endpoint has odd rank, numbering from 1.

More quantitatively, for each shape S of diameter at most H, let m(S) be the largest number of vertex-disjoint occurrences of that shape subject to those endpoint and size restrictions. For every fixed positive integer k,
$$
\sum_{S}\binom{m(S)}k \gg_{c,k} H^2(\log H)^k,
$$
where the sum runs only over shapes whose three pairwise differences are nonold.

**Gap counts.** Three-sum counting gives a uniform upper bound O(1+h^(1/3)) for |A∩I| on every interval of length h, by putting all unordered triple sums in an interval of length 3h. Let P(M)=|D∩[1,M]|. Add each d=a−b≤M to every z∈A∩[0,M] except b. The resulting integers a+z−b lie in [1,2M] and have multiplicity at most two by the proper signed-triple argument in part 3. Thus P(M)≤4M/(|A∩[0,M]|−1)=O_c(M^(2/3)). This argument applies to all of A, even though the endpoints representing d can exceed M.

For fixed H use only A′=A∩[0,H²] and only positive gaps from an odd-ranked vertex to a later even-ranked vertex. Write E for this set of gaps. A prefix of m vertices contains k(k+1)/2 such pairs where k=⌊m/2⌋. All are distinct. Consequently, uniformly for H≤M≤H² and large H,
$$
c_2 M^{2/3}\le |E\cap[1,M]|\le C_2 M^{2/3}.
$$
The fixed parity partition prevents an endpoint of one edge from reappearing in the opposite orientation in another edge. This detail is needed for six-vertex distinctness.

**Triple count.** Split [1,H²] into consecutive integer intervals each of length H. Fix an integer B>1 such that c₂ B^(2/3)>2C₂. For 0≤j<⌊log_B H⌋ the bins lying in (B^j H,B^(j+1) H] contain at least c₃(B^j H)^(2/3) gaps distributed among (B−1)B^j bins. Their average occupancy is ≫H^(2/3)/(B^j)^(1/3)≫H^(1/3). If their occupancies are r_i, discrete convexity gives Σ binom(r_i,3) ≫ H² in each group. Summing in j gives ≫H² log H distinct translated three-point shapes inside single bins.

There are at most H² shapes in all. The mixed old/nonold shapes contribute at most 4H² occurrences by part 3. For all-old shapes the three edges share a common endpoint. The other three endpoints form a triple of A′ of diameter ≤H. Its two outer endpoints are fixed by their positive difference, giving at most P(H) choices in all, and there are O(H^(1/3)) choices for the middle endpoint. Allow either orientation and any common endpoint from A′. The total is O_c(H^(2/3)·H^(2/3)·H^(1/3))=O_c(H^(5/3)). The remaining ≫H² log H occurrences have three nonold shifts. By part 1 their edges share no endpoint in the same orientation, and by the parity partition they share none in opposite orientations.

**Disjoint occurrence count.** For fixed nonold u, each of the four endpoint slots in a pair of gaps x,x+u takes a given value at most twice. For example, write x=c−e and x+u=a−b. With a fixed, b+c−e=a−u∉A, so the proper signed-triple uniqueness argument gives at most two choices. The argument for the other three slots is identical after negation and permutations. In a fixed shape, use the first two edges to control their four slots and the first and third edges to control the remaining two. Their values determine x. A given vertex therefore occurs in at most 12 occurrences of that shape. Selecting one sextet discards at most 72 occurrences meeting its vertices, including the selection itself. It follows that Σ_S m(S) ≫ H² log H, implying the maximum assertion. Padding the list of m(S) with zeroes to H² entries and applying discrete convexity to binom(m,k) proves the displayed moment bound. In particular it gives ≫H²(log H)² pairs of vertex-disjoint occurrences with equal ordered gap offsets.

## Why a single repeated shape can occur on an infinite sparse row

For every fixed finite list of distinct offsets s₁,…,s_k, there is an ordinary infinite B₃ set avoiding every nonzero old difference in S−S yet realizing infinitely many pairwise vertex-disjoint translates x+S inside its positive differences, where S={s₁,…,s_k}. At one finite extension stage introduce independent integer variables x,b₁,…,b_k and use the new pairs b_j,b_j+x+s_j. The coefficients of the b_j in any triple identity force the same number of vertices from each new pair on each side. The coefficient of x forces equal total numbers of high endpoints. When the high endpoints are allocated differently, there must be at least two new occurrences per side. With two new occurrences the change in constant term equals a nonzero s_i−s_j and cannot be compensated by the remaining single old vertex on each side, by the maintained old-difference exclusions. With three new occurrences, distinct high allocations of equal size differ by exchanging one high index for another (for two highs compare complementary low occurrences); distinct s_j prevent equality. With the same high allocation, cancellation reduces to the existing Sidon or three-sum property. Each forbidden old difference involving new vertices likewise cuts out a proper affine hyperplane, including the difference between the paired endpoints, which depends on x. One can take x and all b_j arbitrarily large positive integers outside the finitely many bad hyperplanes, and preserve every earlier stage. The multiscale counting result uses density to control the *number* of such patterns. A proof excluding that density for ordinary B₃ remains open here.

The counting argument is related to the interval-bin method for translates in C_h[g] sets of Peng, Tesoro and Timmons, *Bounds for generalized Sidon sets*, Discrete Mathematics 338 (2015), DOI 10.1016/j.disc.2014.11.006. The removal of the star and mixed-shift contributions above applies it to the directed differences of an ordinary B₃ set. See also the worker's local incidence modules PairRowCharges and PrimitiveQuadFibres for the four-coordinate marginal bounds. The mathematical argument above and its finite replay do not constitute a Lean proof of the upstream problem.

Finite replay using `node verify_difference_transfer_graph.js` enumerates all normalized ordinary B₃ rows up to five vertices in [0,21] and two larger witnesses. Its counts are `{"rows":673,"oldPairs":38856,"genericTransfers":175114,"rectangles":58864,"singleton":7162,"edge":19428,"square":32274,"positiveTriples":60315,"mixed":31423,"primitive":533}`. The replay checks the exact component membership, old and mixed configurations, and endpoint multiplicities in primitive sextets.
