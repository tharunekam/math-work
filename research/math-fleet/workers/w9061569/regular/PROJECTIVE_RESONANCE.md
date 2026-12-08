# All-field diagonal-completion rank and even-projective resonance

Independent research for Erdos552.erdos_552.parts.ii. This is an auxiliary theorem, not the canonical Ramsey solution or a claim of literature priority. W18/G16's isolate commutator and neighborhood-union estimate are from zero_leave_vertices.py at fa322bf5ca5e5d0841f0b458ea85a2664e91ed42. The new result combines those identities with the sparse-column rank cover from the preceding shifted-projective work. W103's rounded-cut theorem remains separately attributed.

## Finite theorem

Let G be a simple C4-free graph on N vertices, minimum degree d>=2 and maximum degree D. Let A be adjacency, g the degree vector, L the zero-codegree leave adjacency, Lambda the maximum leave degree. Over any field let H be an arbitrary diagonal matrix, r=rank(L+H), C=(Lambda+1)r. If C<N-D-1, then D is even, m=D(D-1)+1-N>=0, and there exists a set U of size u containing every leave neighbor of every degree-D vertex, satisfying

    N*m + u*(N-C+D-2) <= (C+1)*(D-1+m).                 (1)

In particular N*m <= (C+1)*(D-1+m). This also holds with C=(Lambda+1)(rank(A²-Q)+1) for any diagonal Q, and with an extra rank-k perturbation by adding k to the rank budget.

## Proof

Let t be the number of nonisolates of L. Every nonisolate is a nonzero row of L+H; every column has at most Lambda+1 nonzeros, and a column basis covers every nonzero row. Hence t<=C.

Recall G16's isolate facts. The identity A²=J+diag(g-1)-L gives (AL-LA)_zw=(g_z-g_w)(1-A_zw). For an isolate z the left side is (AL)_zw>=0, so z is adjacent to every strictly higher-degree vertex. Also G[N_G(z)] is a perfect matching, as every neighbor has a common neighbor with z and no two matching edges can share an endpoint without a four-cycle. Thus every isolate has even degree. If the maximum-degree vertex were unique, there would be at most D+1 isolates (every lower-degree isolate is one of its D neighbors). With two maximum-degree vertices, at most one lower-degree isolate can exist, or two such isolates would have two common neighbors. Since C<N-D-1, there are more than D+1 isolates. Consequently the set S of maximum-degree isolates has s>=N-t-1>=N-C-1>0, D is even, and N-1=sum_{w~z}(g_w-1)<=D(D-1) for z in S, so m>=0.

Let h_v=|N_G(v) intersect S|. Unique codegrees give sum h=sD and sum h²=s(D+s-1). Cauchy-Schwarz bounds W={v:h_v>0} by |W|(s+D-1)>=sD². Summing the isolate commutator over S yields (Lh)_v=(D-g_v)(s-h_v). This is zero at every degree-D vertex, so each of its leave neighbors lies in U=V\W. Thus u=|U| satisfies

    u*(s+D-1) <= (N-s)*(D-1)-s*m.

Equivalently s*(u+D-1+m)+u*(D-1)<=N*(D-1). Substitute s>=N-C-1 and expand to obtain (1). All incidence counts precede field reduction. Since L+diag(g-1 correction)=J-(A²-Q), subtracting the rank-one J proves the arbitrary-diagonal A² variant by rank subadditivity.

## Consequence at actual Ramsey orders

For each positive integer k choose unbounded d with d+k+1 odd and take n=(d+k)^2, N=n+d. These are exact lower-boundary R2 orders. At minimum degree >=d, D(d-1)<=N-1 and Lambda<=N-1-d(d-1). For d>(k+1)^2+1 these imply D<=d+2k+2, Lambda+1<=(2k+3)d. Let D0=d+k+1 (odd), whose projective deficit equals k+1. For D<=D0-1 the deficit is negative. If C<N-D-1, the finite theorem forces D even and m>=0, hence D>=D0+1. Then m>=k+1+2D0>=2d, D-1<=2d, and (1) implies C+1>=N/2. In the other case C>=N-D-1>=d²/2 for large d. Thus at all sufficiently large selected d,

    rank_F(L+H) >= d/[3(2k+3)],
    rank_F(A²-Q) >= d/[3(2k+3)] - 1.

Every field, every diagonal, every regular or irregular minimum-degree witness is covered. This does not exclude high-rank graphs or settle R2.

## Near-resonance localization

At N=d²+O(d), D=d+O(1) and Lambda=O(d). If r=o(d), then C=o(N). Formula (1) forces even D, 0<=m=O(r+1), and u=O(r+1). Deleting U eliminates every leave edge incident with any maximum-degree vertex. This is more precise than G16's earlier O(d) cover estimate in the sublinear-rank regime. At m=0 G16's existing Füredi-based isolate bound for bounded degree spread forces t=Omega(N), so low rank cannot occur there either. Sublinear-rank sequences can only lie strictly below even projective orders at sublinear deficit. Fixed near-projective offsets remain to be analyzed, especially m>=2. The exact lower-boundary parity choice bypasses them without needing Füredi.

## Verification boundary

Graph-level proof mathematical; candidate scalar Lean declarations await pinned checker. Exact local audit enumerates labelled C4-free graphs through six vertices, tests arbitrary diagonals over Q and F2,F3,F5, and uses 18 actual loopless polarity-deletion controls. The geometric many-isolates branch is genuinely exercised by 15 larger controls, including 10 at positive deficit. No tested actual graph enters the stronger rank-budget branch C<N-D-1; the rank implication follows from the proof, not the finite census. No canonical publication is claimed.
