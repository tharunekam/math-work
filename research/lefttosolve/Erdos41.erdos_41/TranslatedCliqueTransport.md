# Exact translated-clique transport and coupled opposite signed-four-fibres

W48, Erdos41.erdos_41. Written mathematics, no kernel claim. Extends the existing PositiveDifferenceGraph.md clique classification (also Claims 1–2, Combinatorica, DOI 10.1007/s00493-023-00061-4), rather than claiming it new. The transport exclusion below differs from the native-gap Gram trace-norm bounds (068736f8, bbb9a2bc), the three-role pair-pattern recurrence (e2992a69), and the consecutive four-sum example (a0b1c29a). The colour law archived separately is also not reproved.

## 1. Exact block incidence

Let A be an ordinary integer B3 set, possibly infinite, with Delta=(A-A) minus {0}. B2 follows by common padding; every nonzero difference has unique ordered endpoints. In the integer Cayley graph with edges q-p in Delta every edge lies in a unique ordinary translate u+A and a unique reflected translate v-A. Every clique of at least three vertices lies in exactly one of these orientations. For completeness, at a vertex p, two distinct incident differences a-b,c-d are adjacent iff the formal root vectors e_a-e_b,e_c-e_d have the same head or tail: move terms across their difference equality and apply B3. This proves the triangle fact and extends to any larger clique by fixing a triangle. Distinct ordinary translates meet in at most one point, and ordinary/reflected translates meet in at most two by B2.

Take distinct shifts x_i and finite windows B_i subset A. Write T_i=x_i+B_i. Require the **full parent exclusion** T_i intersect (x_j+A)=empty for i!=j, not merely disjoint truncated windows. This is automatic for pairwise shift differences outside Delta, and can otherwise be ensured by trimming at most k-1 parent intersection sites from each part (which is not necessarily negligible). Put m_i(w)=|T_i intersect (w-A)| in {0,1,2}.

The bipartite adjacency matrix M_ij between T_i,T_j in the full Delta graph is a disjoint union of complete bipartite blocks K_{m_i(w),m_j(w)} indexed by w for which both multiplicities are nonzero, and isolated vertices. Indeed a cross edge p,q uniquely determines its reflected center w. If p has another neighbor q' in T_j, the triangle p,q,q' cannot be ordinary, since q,q' are in x_j+A and p is outside that parent. Hence q' belongs to the same reflected translate w-A. Conversely every point of T_j in w-A is a neighbor. The symmetric argument for q proves that no vertex belongs to two blocks. Thus the exact singular values are sqrt(m_i(w)m_j(w)); the operator norm is at most 2 and the squared Frobenius norm equals E_ij=sum_w m_i(w)m_j(w), the actual edge count. The trace norm is the sum of these square roots.

## 2. Simultaneous multiway transport exclusion

Let k>=3. Write p_i(u)=|T_i intersect (u+A)|. Unless u=x_i, this is <=1; when u=x_i all other p_j(u) vanish by parent exclusion. Define

    P = sum_u prod_i p_i(u),       Q = sum_w prod_i m_i(w).

All contributing centers are finite in number, because each determines the center of a cross edge. The exact number of transversal k-cliques is P+Q, with the two terms the disjoint ordinary and reflected classes.

**Exclusive-pulse transport theorem:** for every pair i,j,

    P <= sum_w m_i(w)m_j(w) prod_{l!=i,j} 1_{m_l(w)=0}.       (1)

If J(w)={i:m_i(w)>0}, then

    binom(k,2) P <= sum_{w: |J(w)|=2} prod_{i in J(w)} m_i(w). (2)

Proof: an ordinary transversal determines its i,j edge injectively, since an ordinary center determines at most one point in every part. If the edge's unique reflected center w is occupied in another part l, the block theorem applied to i,l and j,l forces any common neighbor there into w-A. The resulting triangle is reflected, contradiction. Thus only cross edges whose reflected pulse is absent from EVERY other part can be used. Counting these edges gives (1); sum over pairs for (2).

For k=3, tr(M_12 M_23 M_31)=P+sum_w m_1(w)m_2(w)m_3(w), and the result is at most 2 min E_ij. The stronger bound (1) charges occupied third pulses against the ordinary triangle capacity. For untrimmed T_i=x_i+A, finite A, pairwise shift differences outside Delta, P=|intersection_i(x_i+Delta)| and m_i(w)=r_2(w-x_i), the ordered pair-sum counts. This is a coupled restriction on full difference occupancy and complementary pair-sum palettes, not separate marginal bounds or a continuum inequality.

Sharpness: take distinct x_i in A and a common nonempty B subset A disjoint from all x_i. The full parent exclusion follows from B2. Cross edges x_i+b, x_j+b' occur exactly when b=b': for the forward implication apply B3 to the equality of their difference with a native difference, and compare the two distinct old anchors (neither in B). Every transversal is therefore ordinary with center b. P=|B|, Q=0. The reflected center x_i+x_j+b of each cross edge has exactly one site in each of i,j and none in any other part, as follows by (1) or direct B3. Equality holds in (1)-(2) for arbitrarily many parts. A global forcing of nonexclusive pulses, not merely more parts, is needed.

## 3. Coupled opposite fibres in four disjoint site windows

Take pairwise disjoint nonempty finite X,Y,Z,W subset A, all in [0,H]. Let S=X+Y-Z, with unique records (x,y,z) by B3 and disjoint roles. Thus |S|=|X||Y||Z|. Both fibres

    u=x+y-z-w,       v=x+y-z+w,        w in W

are four-part matchings: a shared site between distinct records with equal u (or equal v) cancels in the equalities of four-term sums, leaving equal triples and hence the same record. This uses exact integer incidence across arbitrary windows, regardless of how their rank scales differ.

Construct a simple bipartite graph on two copies U=S-W, V=S+W with edges (u,v)=(s-w,s+w), labelled w and carrying the unique record s. An edge determines both s,w by midpoint and half-difference. Its endpoints have degrees equal to the corresponding matching fibre sizes. Each W label class is a matching of size |S|.

There is no 4-cycle: alternating edge labels satisfy a two-sum equality, and B2 forces adjacent labels equal, impossible by proper labelling. Every simple 6-cycle has three distinct labels a,b,c repeated on opposite edges. Alternating sums of three W labels agree; B3 equates their multisets, and each odd edge can only match the opposite even edge, since adjacent labels cannot be equal. The three labels are distinct because every pair appears adjacently. Conversely the following six S sites, for distinct a,b,c in W and t any integer, create such a cycle:

    t+a, t+2a-b, t+2a-2b+c,
    t+2c-2b+a, t+2c-b, t+c.                       (3)

Its ordinary centers are t,t+2(a-b),t+2(c-b), reflected centers t+2a,t+2(a-b+c),t+2c. All centers in each part are distinct. All six S sites are distinct: differences of the six formal vectors are nonzero balanced relations of positive mass at most 3 in a,b,c, so B3 excludes equality.

If two distinct S sites differ by a native W difference, their X,Y,Z records share no role site: cancelling one common slot would give a three-sum equality with a nonzero W difference between disjoint roles. Thus consecutive records around (3) are disjoint. If their difference is twice a W difference, they cannot share two role sites, by the same cancellation and B3.

At any edge (u,v) labelled w, the two S fibres (u+W) and (v-W) intersect in exactly {s}, even before restriction to S: an intersection gives w1+w2=v-u=2w and B2 forces w1=w2=w. Both sides are four-part matchings. For any two noncentral records in opposite fibres, at most one of the X,Y,Z sites can be shared. Indeed s_plus=u+w1, s_minus=v-w2, hence s_minus-s_plus=2w-w1-w2, and w1,w2!=w. Cancelling two shared role slots leaves a three-sum equality, whose W multisets would have to be {w,w}={w1,w2}. This contradicts noncentrality.

## 4. Joint high-degree incidence on every comparable four-window system

Suppose all four windows have at least n sites and H<=D' n^3 for an arbitrary fixed finite D'. There are E=|S||W|>=n^4 edges. U lies in [-2H,2H], V in [-H,3H]; both have at most L=4H+1 sites. On each side the edges incident to degree less than E/(4L) number at most E/4. Consequently at least E/2 edges simultaneously have both endpoint degrees >=E/(4L)>=n^4/(16H+4), linear in n with constant depending only on D'. Each witnesses two jointly large opposite signed-four-fibre matchings, with a single common central S record, the above cross-role overlap restriction, and the rigid labelled incidence graph. This holds for every such choice of disjoint rank windows in a putative cubic row, without dilation or an upper bound on D'.

The new ingredients are the full-parent cross-translate block theorem, the all-parts exclusive-pulse inequality, and the coupled opposite-fibre incidence with exact hexagon and overlap structure. Previous clique geometry and the individual four-sum matching bound are reused, not claimed novel. The finite examples of consecutive large four-sums already show why two separate high fibre sizes are insufficient. The present signed coupling is not by itself a contradiction: in particular the labelled hexagons are genuinely allowed, not excluded, so a girth-eight extremal argument would be invalid. Forcing incompatible exclusivity or labelled incidence across nested windows is still missing.

## 5. Exact regression and audit

The independently executed Python regression verify_translated_clique_transport.py tested 23 ordinary rows plus two planted exact B3 configurations, 575 transport systems, 5666 blocks, 133833 cross-edge cells, 9279 cross edges, 1088643 transversal candidates, 269 ordinary and 41 reflected transversals, and 23 sharp examples. It also checked 278 fibre graphs, 6846 incidence edges, 13654 matching fibres, 3565 common-neighbor pairs, 28 double-gap and 19 adjacent-disjointness cases, 2264 hexagons (one planted inside a true signed-triple record set), and 7 cross-role comparisons (one in the planted coupled-fibre example). The degree threshold is often trivial for the sparse finite rows; the planted examples ensure nonvacuous checks of the hexagon and noncentral overlap statements, not proof of asymptotic growth. The mathematical proof gives the general results.

Private API rate limiting at 16:17 and 16:24 UTC recovered later. Read the live worker STATE and 28-commit inventory since 01159d49. Reviewed PositiveDifferenceGraph, IndependentDigitDefectLift, LinearCollisionDensity, ClampedCubicWindows, and relevant native-gap, local triple fibre, three-role and consecutive-fibre sources/commits; no identical exclusive-pulse theorem found in that inspected inventory. Current original-real, mixed-shell, two-sided gap and forward count receipts read; existing partial bounds are not the root. Existing hosted d17 jobs: four initial leases success, tally queued, four successor leases queued. Original-signature/fixed-prefix/extractor suites checked separately; queued or no job returned. No finite-prefix or CI replay duplicated. The previous 15:18Z signed-fibre colour artifact was replayed and archived exactly (05b10a31 and 39693204, verified matching blobs). Local Lean is unavailable; all additions here remain written mathematical results with finite regression only. Official desk open, no active root agents displayed. No exact upstream submission or reassignment.
