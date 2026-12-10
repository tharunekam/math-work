# Binary-surplus rigidity and the first admissible two-degree histogram (G21)

This uses the existing paired_leave_bound.py odd-neighborhood matching and private-pair incidence bound, rather than replaying the previously excluded c <= (t+1)(q-t) profiles. Throughout, q,t are even integers, t>=2, q>t²(t+1), N=q²+q+1-t. Let G be an actual simple C4-free graph, all degrees q or q+1. Write C for degree q, O for degree q+1, and c=|C|. Let A be adjacency, L the leave adjacency, x=1_C, h=Ax, and ell_C(v)=(Lx)_v. The two-step identity gives leave degree ell(v)=q*1_C(v)-t+h_v. The odd original degree on O implies ell>=1 by the existing neighborhood matching argument. Define z=h-(t+1)1_O; it is nonnegative integral. Then

    S=sum z=(q+t+1)c-(t+1)N.

As in the baseline, parity forces c odd and S>=0 implies c>=c0=(t+1)(q-t)+1. We address precisely this first admissible histogram c=c0, not the already excluded ones. Here S=q-t²(t+1), so S+t<q.

## New row-to-support implication

For every vertex w in O, the exact identity

    (Az)_w = (A²x)_w - (t+1)(g_w-h_w)
           = 1 - ell_C(w) + (t+1) z_w

follows from A²=J+diag(g-1)-L and c=c0. If a vertex v has z_v>=2, each of its original neighbors w in O satisfies (Az)_w>=2 (all z are nonnegative), so z_w>=1. There are at least q-t-z_v such neighbors: exactly q-z_v if v in C, exactly q-t-z_v if v in O. They are distinct and do not include v. Their total surplus plus z_v is at most S. Consequently q-t-z_v <= S-z_v, or q<=S+t, contradiction. Thus

    z_v in {0,1} for every v; sum z_v²=S.

This is a graph-level theorem. It does not assume any bound on leave degrees or regularity of the leave, and it includes zero reciprocal pairs. In particular C induces a matching plus isolates. More generally the same row identity at c=(t+1)(q-t)+s gives (Az)_w=s-ell_C(w)+(t+1)z_w, hence for every vertex with z_v>s,

    (g_v-h_v) * ceil((z_v-s)/(t+1)) <= S-z_v.

The general inequality may permit heavy surplus vertices when s>=3, so we do not claim exclusion of those histograms.

## Exact strengthened private-pair exclusion

Use the baseline notation T=sum_{v in C} z_v, e_O for internal O leave edges, and D_t=t(t-1)(t+2). Counting leave degrees on both classes and covered pairs of C gives exactly

    2 e_O = F + 2 t T - sum z²,
    F = c(c-1)-(2t+1)S-t(t+1)(N-c)-t(N-2c),
    F = S² + D_t S at c=c0.

The first identity follows by writing 2e_C=c(c-1)-sum_v h_v(h_v-1), and 2(e_C-e_O)=t(N-2c)+2T. Substituting h=z+(t+1)1_O yields the displayed F. The final polynomial identity is exact. Since z²=z, we now have

    2 e_O >= S²+(D_t-1)S.

Each O-O leave edge touching a positive z vertex is counted in at most the sum of those vertices' leave degrees, <=2S. Every remaining O-O leave edge is an isolated two-vertex leave component with both original degrees q+1 (odd). Let p be their count. Thus e_O<=2S+p and

    2p >= Unew := S²+(D_t-5)S.

Here S>=2 is even, D_t>=8, so Unew>=10 and p>=2. The existing private-pair incidence theorem gives (2p)²+(t-3)(2p)<=(q-2)N. Its left side is increasing for 2p>=Unew>=10, hence the new exact necessary condition is

    Unew²+(t-3)Unew <= (q-2)N.

The previous bound used Uold=(D_t-4)S; Unew-Uold=S(S-1)>0. This is a strict strengthening of that baseline at every allowed parameter. In particular, at q>=2t²(t+1), S>=q/2, q>=24, Unew>=S²>=q²/4. Then Unew>=6q and Unew-1>=5q. Therefore Unew²+(t-3)Unew >= Unew(Unew-1) >= 5q³/4 > q³ > (q-2)N. The last strict inequality follows by expanding N, using t>=2 and q>=24. Contradiction.

**Consequence.** For every fixed even t>=2 and every even q>=2t²(t+1), there is no C4-free graph with degrees q,q+1 and precisely c0 vertices of degree q at N=q²+q+1-t. At t>=4 the elementary degree cap (N-1)/(q-1)<q+2 means this covers every graph of minimum degree at least q with that histogram. Such graphs must have at least c0+2 low-degree vertices, and their edge count obeys

    |E(G)| <= q(q+1)²/2 - tq + t²/2 - 1.

The earlier parameter-dependent private-pair bound did not imply this for fixed t and arbitrarily large q. This is still only an improved edge/degree-histogram restriction at these orders: other degree histograms, regular witnesses and the full universal Ramsey statement remain open. For t=2, maximum degree q+2 is not ruled out by the elementary cap, so the two-degree assumption must be kept. This argument uses the actual odd-degree matching and incidence theorem from paired_leave_bound.py (and the earlier W18 commutator), preserving attribution; no claim of external novelty.
