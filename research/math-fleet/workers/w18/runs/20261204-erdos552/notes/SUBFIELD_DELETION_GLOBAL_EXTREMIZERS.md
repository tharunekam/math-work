# Genuine constrained edge-count maximizers need not be regular

2026-12-04 UTC, w18 generation 4. Paper theorem and independent exact finite checks. Not a proof or disproof of the full root, nor a new Lean certificate.

## 1. Main theorem

Let q be a binary prime power with a subfield of order s >= 4, and assume q >= s²+s−1 (in particular q=s^m for any m>=3). Write N=q²−1 and b=s²−1. There is a C4-free simple graph H of order N and minimum degree q−1 with

    e(H) = qN/2 + (s−2)b/2.

Consequently **every** global edge-count maximizer among C4-free graphs on N vertices with minimum degree at least q−1 is irregular. Its minimum degree is exactly q−1 and its maximum degree is q+1 or q+2. This is a statement about genuine constrained global maximizers, not just saturated local non-maximizers. For q=s³ the gain over the q-regular competitor is q/2−q^(2/3)−q^(1/3)/2+1, asymptotically q/2. It follows in particular that the q-regular competitor used in the preceding two generations does not maximize even among induced subgraphs of the same projective polarity graph.

This refutes the shortcut that choosing an edge-count maximizer at every order might automatically give a regular witness, already at infinitely many near-square orders in the r=Theta(d) regime (d=q−1, r=3q−4). It does not assert that global extremizers are never regular or decide whether arbitrary fixed-loss witnesses exist at all sufficiently large orders.

## 2. Construction

On PG(2,q) use the simple polarity graph P associated to the nondegenerate symmetric form

    B((x,y,z),(X,Y,Z))=xX+yZ+zY.

Distinct vertices are adjacent when B=0. The two polar lines of distinct points intersect in a single point, so every distinct pair has at most one common neighbor even after loops are excluded. The absolute line A0 consists of the points with x=0; its q+1 points have degree q. All other points have degree q+1. The pole p0=(1,0,0) is nonabsolute and its entire neighborhood is A0.

Identify affine points (1,x,y) with F_q². Between two such nonzero vectors u,v the adjacency equation is det(u,v)=1 (in characteristic two). Every nonzero affine vector has exactly one absolute neighbor, its direction [0:u]. The zero vector p0 has no affine neighbors. The absolute points are pairwise nonadjacent in the simple graph.

Let B0=F_s² minus {0} inside F_q². Its b=s²−1 vectors have precisely s+1 directions. Because q−s>=b, choose any set C of b absolute points outside those subfield directions. Put A=A0 minus C, and delete

    D={p0} union A union B0.

This set has 1+(q+1−b)+b=q+2 points. Let H=P−D. Its order is q²−1.

For any nonzero affine vector v outside F_s², there are at most one x in B0 with det(v,x)=1. Indeed, if two distinct such x,y exist and are proportional over F_s, their equal nonzero determinant values force the proportionality factor to be 1, a contradiction. If independent, the two equations uniquely determine v in F_s² because the coefficient matrix and right-hand sides are in F_s; again a contradiction. Thus an affine survivor loses at most one B0-neighbor, at most one A-neighbor, and no p0-neighbor. Its degree is at least q−1. An absolute survivor in C loses precisely p0: no B0 has its direction and there are no absolute-absolute edges. Its degree is q−1. This proves the degree condition and exact minimum. C4-freeness follows by inheritance.

## 3. Exact edge gain (two independent derivations)

Each vertex of B0 has exactly s neighbors in B0, since the nonzero F_s-linear functional det(u,−) has s solutions of value 1, none zero. Each also has exactly one neighbor in A, its subfield direction. The only other deleted edges are the |A| star edges from p0. Hence

    e_P(D)=|A|+b+sb/2=q+1+sb/2.

The full polarity graph has q(q+1)²/2 edges, and the sum of degrees of D is (q+2)(q+1)−|A|. Subtract that sum and add back e_P(D). Using N=q²−1 gives

    e(H)−qN/2 = |A|+e_P(D)−2(q+1)
               = (s−2)b/2 >0.

For an independent derivation, compute the entire degree distribution. On a subfield direction, no surviving affine vector has a B0-neighbor: writing v=lambda*u with u in F_s² nonzero, any nonzero determinant det(u,x) lies in F_s, whereas lambda is outside F_s. On a non-subfield direction, choose a representative u. The map x -> det(u,x) on F_s² is injective, since a nonzero vector in its kernel would give a subfield direction. Every nonzero x thus determines one distinct nonzero scalar lambda with det(lambda*u,x)=1. Precisely b affine points on each such direction have one B0-neighbor. All q−1 nonzero affine points on such a direction survive. The b directions in C contain b(q−1−b) points with no deleted neighbor, of degree q+1. The q−s−b non-subfield directions in A each contribute b affine points with two deleted neighbors, of degree q−1. The b surviving absolute points also have degree q−1. All others have degree q. In summary,

    n_(q+1)=b(q−1−b),
    n_(q−1)=b(q−s−b+1),
    n_q=N−n_(q+1)−n_(q−1).

Their degree sum exceeds qN by b(s−2), giving the same edge formula. The construction and distribution are independent of which admissible C is selected.

## 4. Unrestricted consequence for global constrained extremizers

The maximizer exists by finiteness, because H is feasible. Every C4-free graph of order N and minimum degree at least q has maximum degree at most q: for any vertex x the distinct length-two endpoints number sum_(y adjacent x)(deg(y)−1) >= deg(x)(q−1), at most N−1=q²−2. If deg(x)>=q+1 this gives q²−1<=q²−2, impossible. Therefore such a graph is q-regular and has exactly qN/2 edges. (The symplectic graph in the preceding note realizes that bound.) Since H has strictly more edges, a constrained maximizer cannot have minimum degree q or more. It has minimum q−1 by the constraint and maximum at least q+1 by the average degree. The same local endpoint count using q−2 yields maximum <= floor((q²−2)/(q−2))=q+2 for q>=5.

In particular, if m_i denotes the number of vertices of degree q+i in a maximizing graph, where i=-1,0,1,2, then

    m_1+2m_2−m_(-1) >= b(s−2).

At least b(s−2)/2 vertices have degree above q. No projective embedding assumption on the maximizing graph is used here. The explicit competitor itself has maximum q+1. For q=s³, s=2^a>=4 with a unbounded, the construction gives the claimed linear edge surplus and infinitely many orders at which every constrained maximizer is irregular. It is not enough to exclude all orders of a bounded-gap family or to resolve the original infinitude statement.

## 5. Independent verification and scope

The experiment check_subfield_deletions.py implements binary-field multiplication by polynomial reduction, verifies the field tables, identifies the subfield as the roots of x^s=x, and enumerates the actual polar neighbors of every deleted point. It computes the retained degree histogram by direct removed-incidence counts, independently of either edge-gain derivation. At q<=64 it additionally enumerates every surviving two-path, marking its pair of endpoints to verify that no endpoint pair repeats (an exact direct C4-freeness check), and independently checks the full surviving degree histogram. At q=256 and 512 only the full deletion incidences and degree histogram are computed; C4-freeness at these and all other parameters is supplied by the paper polarity argument, not a finite enumeration of all endpoint pairs.

Local source SHA256 e0d2fbb4d3dda26f8bfe65783b150745b7d46f41c48ccac671356b11a6e427a4; stdout SHA256 b1fc799697d9f2aaabbadeea13b61b9a1b5057f05bfa889b55576ea51ac4f101. The q=64 cases (two different C choices) each checked 8,258,130 distinct two-path endpoint pairs. The q=512 degree check covered all 262,143 surviving vertices. The q=8, s=2 control has zero gain, so the strict conclusion appropriately requires s>=4.

The unchanged 73 helper declarations are still the only Lean-certified mathematics in this run directory. This new theorem has paper proofs and independent finite verification, not a kernel certificate or independent external-agent review. No exact root proof, official checker verdict, upstream submission, or prize claim. A next obstruction route must permit irregular genuine global maximizers and exploit their exact excess/defect structure without assuming a regular graph. On the construction side the subfield method yields isolated prime-power parameters, not the required bounded-gap family; it is useful for designing competitors at a fixed order, not for all-order interpolation.
