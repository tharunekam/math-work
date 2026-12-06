# First differences of the signed sphere polynomial from primitive-row intervals

Write g_j for the number of matrices of word length j in the original four-marked SL(2,Z/n), n≥3. Work on the disjoint cycles of left multiplication by T. Each has n distinct signed phases and corresponds to one physical primitive bottom row. The gated integral-row theorem in exact-primitive-row-word-metric.md gives an independent arithmetic specification of the occupied phases at every radius: each primitive signed integral lift v supplies an interval centered at its completion phase, born at weight w(v), then increasing by one at both ends per unit of radius. Take the union, with phases reduced modulo n. The following identity applies to these unions even when they split into arbitrarily many intervals, coincide, or fill their circle.

Let A=B_{j−1} be the occupied set. On each cycle use the closed radius-one dilation D=N[A], which includes A, and let C=B_j∖D be the effective births. Put b_j=|C|. These are the newly occupied centers not already reached by an older interval. In particular b_j can be computed by filtering the weight-j primitive lifts against D, counting coincident new phases only once. All quantities below are summed over the physical cycles.

* The loss L is the sum of 1, 2 and 1 over old complementary gaps of lengths 1, 2 and 3, respectively. An initially empty circle and a full circle contribute zero.
* The payment c is the number of birth cells in N²[A]∖D. It counts distinct cells, even if an old interval approaches from each side.
* Count each maximal nonfull run of consecutive birth cells once. Denote this count by r. A whole circle of births has no ends and contributes zero. At an oriented end x in direction e∈{−1,+1}, x is a birth and x+e is not a birth. The end is blocked when x+2e or x+3e belongs to A. Let w equal 2r minus the number of blocked ends.
* Let k count phases q outside C for which both q−1 and q+1 lie in C. This last number uses just the simultaneous birth set.

For every j≥1, including a final comparison whose next rank is zero, the exact difference is

    g_{j+1} − g_j = b_{j+1} − b_j − L − c + w − k.                 (1)

In particular, if H=b_{j+1}−b_j−L−c, then

    H + ceil(w/2) ≤ g_{j+1} − g_j ≤ H + w.                         (2)

This gives sufficient tests for both monotonic directions without k, and (1) gives a necessary and sufficient arithmetic comparison using only two consecutive lists of new primitive lifts and the old phase intervals. All radii and all levels are allowed. No hypothesis about the first maximum is needed for either identity.

## Proof

For A in a union of cycles put E(A)=|N[A]∖A|. By partitioning the new sphere into phases reached by dilation and effective births, g_j=E(A)+b_j and g_{j+1}=E(D∪C)+b_{j+1}. On an old complementary gap of length h in a nonempty circle, one dilation fills min(2,h) cells and the next fills min(2,max(0,h−2)). Their difference gives precisely the three loss coefficients above. Hence E(D)=E(A)−L.

Compare the outside of D∪C after one dilation with the outside of D after one dilation. Exactly c old boundary cells are now occupied by C. All new boundary cells are neighbors of C outside N[D] and outside C. An oriented end (x,e) targets such a cell if and only if x+e is outside N²[A]. The five cells within two of x+e are x−e,x,x+e,x+2e,x+3e. Since x∈C, the first three are already outside A. This proves the directed blocking rule including coincidences on small circles.

Each fresh target has one or two incoming ends. A double hit has neighbors in C, and conversely any q outside C with both neighbors in C lies outside N²[A]: the union of the closed one-neighborhoods of these two birth cells contains the entire closed two-neighborhood of q. This also holds at n=3, where the two neighbor phases are still distinct. Therefore exactly k of the fresh targets are hit twice, so their number is w−k. Now E(D∪C)=E(D)−c+w−k. Substitution proves (1). The two incoming ends at every double hit give 0≤2k≤w, proving (2). At n=2 the two orientations have the same neighbor; its original polynomial is 1+2x+2x²+x³ and can be checked directly.

## A uniform signed birth budget without the next layer

For every n≥3 and every j≥2 there is an injection of effective births at j+1 into nonbirths at j. Consequently

    b_j + b_{j+1} ≤ g_j,    b_{j+1} ≤ E(B_{j−1}).

The exceptional short comparison j=1 really can violate this assertion. The signed argument below repairs the unequal translation lifts; simply passing to the central quotient would lose a potential pair of births.

If y is born at j+1, its predecessors all start with an S move. Any such predecessor x at j is a nonbirth for j≥2. Otherwise concatenate shortest spellings to start a geodesic for y with two adjacent S letters. Their signs must agree, since inverse signs cancel. Their product is the central −I. If any other S occurs, flipping its sign absorbs the central element and shortens the spelling by two. Hence the remaining word has only T letters, at least one since j≥2; commuting the central element past them produces a shortest spelling of y beginning with a T letter, contradicting its birth.

Group the births by antipodal pair {y,−y}. The pair has the same two candidate predecessors {Sy,−Sy}, disjoint from those of every other pair. Assign distinct genuine predecessors whenever possible. A deficit can occur only when both y and −y are born at j+1 and just one of the candidates has length j. Any shortest spelling containing an S gives a spelling of the opposite lift of the same length by flipping that S. Thus unequal candidates must be {T^k,−T^k} with the positive lift shorter: a shortest spelling of the negative lift contains an S, and every shortest spelling of the positive one consists only of T letters. It follows that |k|_n=j and d(−T^k)>j. There is at most one deficit per such k.

For j≥3 choose a shortest directed exponent path 0,e,2e,…,je=k on the translation circle. Its negative lift starts at −I of length 2<j and ends above j. Let m be the first index on that path with d(−T^{me})=j. The unit Lipschitz condition gives 1≤m<j and the preceding phase has length j−1, so this is a nonbirth at j. Neither S-neighbor of this compensating point can be a birth at j+1: both ±ST^{me} have spellings of length m+1≤j. It is unused in every preceding assignment. Distinct deficit exponents give distinct compensating points, because their paths go in opposite directions for fewer than j≤n/2 steps, with neither compensation at phase zero. This completes the global injection, including even levels at the cyclic antipode.

For j=2 only the radius-three ball is needed. Over the integers the three counts (g₂,b₂,b₃) are (11,5,4). Every radius-three spelling has entries bounded by 2³=8, so reduction is injective on that ball for n≥17 and preserves the birth test there: a predecessor at level at most two can be tested by a word of length at most three. For 3≤n≤16, the verifier below checks the same inequality directly (the triples at 3 and 4 are (9,5,0) and (10,5,2), and at 5 through 16 they are (11,5,4)). The integral counts also follow from the finite radius-three computation at n=17 by the stated injectivity.

In particular g_{j+1}≤E(B_j)+E(B_{j−1}) for j≥2. Combining with (1) gives a descending test that requires no knowledge even of the next births: E(B_{j−1})−b_j−L−c+w−k≤0 suffices. The coarser test dropping k already succeeds on several actual terminal comparisons.

## Replay against independent signed polynomials

The verifier builds signed SL(2,Z/n) using a determinant-one Bézout section over the primitive rows. A right multiplication by each of S,S⁻¹,T,T⁻¹ induces one row transition and cyclic shift, which commutes with left T. One breadth-first search from the actual identity computes the physical depths. The checker obtains births, losses, payments, directed blocks and double hits by local cyclic comparisons. Starting only from g₀=1,g₁=4 it reconstructs each polynomial by (1) and compares every coefficient both with its own sphere counts and with the independently archived signed-sphere-polynomials-2-1024.csv.

Across the 20,408,712 physical matrices at 3≤n≤99, the first modal index gives 1,714 nondecreasing comparisons and 687 nonincreasing comparisons. Omitting k entirely, (2) certifies 1,639 of the former (including the initial 97) and 678 of the latter. All nine unresolved descending comparisons are the first steps off the mode, at n=6,18,30,45,62,71,76,79,86. Nineteen profiles are fully certified by the two bounds alone. Formula (1) reconstructs all 2,304 comparisons beyond the 97 initial steps fixed by the four signed marks. These are finite checks on the signed graphs. The remaining uniform problem is an inequality on effective births, old gaps and blocked ends as the radius passes the mode.

The stock file PrimitiveRowGeometry.lean has two additional declarations. interval_rank_exact checks the arithmetic transfer from the proved incidence identities, and interval_incidence_bounds checks the integral ceiling bound. The group and cyclic incidence arguments are provided above; those arguments are distinct from the scope of the Lean declarations.
