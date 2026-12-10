# Positive-Q fan concentration and weighted reciprocity (G22)

Continuation of fan_block_boundary.md, hub_fan.md and heavy_neighborhood.md, retaining the existing paired_leave_bound.py baseline. The result excludes actual two-degree witnesses at additional histograms and gives an explicit finite threshold. It is not an unrestricted Ramsey root proof.

## Statement

Fix even t>=2, odd 1<=s<=t^2+1, and an integer 1<=u<=t. Write b=t-u and
    Q=t(t+1)+tu^2+(2(s-1)-2t^2-3t)u.
For all sufficiently large even q, a C4-free simple graph of order N=q^2+q+1-t, with degrees q and q+1 and exactly c=(t+1)(q-t)+s vertices of degree q, requires
    Q >= t-2u.
In particular Q<t-2u is a new exclusion, strengthening the old negative-Q test whenever t>2u. The explicit sufficient threshold below applies uniformly in t,s,u. For t>=4 the existing elementary degree cap gives the two-degree assumption automatically for minimum degree at least q.

Use the prior unique-heavy-vertex theorem at q>=100(t+1)^5. Let C,O be the low/high degree classes, z=A1_C-(t+1)1_O, v the unique heavy vertex, H=N(v) subset C, I=1_C(v), m=q+1-I, a=2e_G(H)<=m, and U=C minus (H union {v}). Set
    M=t+s+4s(t+1), R=sum_{x in O minus {v}} z_x, ell=|L(v) intersect O|,
    K0=t^2+t(1-I)+1-s.
All light z lie in [0,M], S=sum z=sq+(t+1)(s-t^2-1)<=sq, z_v=q-t(1-I), and sum_H z=t m-K0+ell.

## Strengthened concentration for positive surplus

Let J_h={x in O minus {v}: z_x=0, L(x)={h}} for h in H. These sets are disjoint, every x in J_h is adjacent h by odd-neighborhood matching, and the fan-block lemma applies to each nontrivial J_h. A one-element fan also has no leave edges inside its single block, and the empty case is vacuous.

For each h in H the established C-row identity is
    (Az)_h=s-t^2-1+t z_h+|L(h) intersect O|.
Its left side receives at least q-t from v. Positive light O vertices have total leave degree at most 2R, and the heavy O vertex contributes at most one per h. Thus, writing Cstar=t+t^2+1-s+tM+1 (an intentionally loose constant),
    |J_h|>=q-Cstar-b_h,     sum_h b_h<=2R,
where b_h counts positive light O leave neighbors. Let J be the union of J_h and E=O minus J. As m>=q, m<=q+1<=2q and R<=sq, one obtains
    |E| <= Bq,    B=2Cstar+2s+2.
This bound does not require Q=0 or bounded R.

For ANY leave edge xy with x in O minus {v} and y in U (including positive z_x), at most one endpoint belongs to B(h)=union_{w in J_h}(N(w) minus {h}) for each h: x has original degree q+1, so the exact fan-block lemma forbids its leave neighbors anywhere in B(h) if x is in B(h). Neither endpoint is h, and each has at most one neighbor in J_h because fan vertices already share h. Consequently
    d_J(x)+d_J(y)<=m,
    d_E(x)+d_E(y)>=q-2(t+1+M)-1.
For q>=6(t+1+M)+3, at least one endpoint has d_E>=q/3. Let X={w:d_E(w)>=q/3}. Unique codegrees give sum_w binom(d_E(w),2)<=binom(|E|,2); for q>=12 every member of X contributes at least q^2/24. Hence
    |X|<=D,    D=12B^2.

For y in X intersect U, the C-row identity bounds its O leave degree above by
    M^2+t^2+1-s+sum_{x in N(y) intersect (O minus {v})} z_x.
There is no heavy neighbor of y. In summing over X intersect U the repeated positive-O contribution is at most M binom(D,2), since each pair of vertices in X intersect U has at most one common original neighbor and n-1<=binom(n,2) for n>=1. Thus the aggregate leave degree there is at most
    D(M^2+t^2+1-s)+R+M binom(D,2).
For any other U-light-O leave edge, its O endpoint belongs to X and has leave degree at most M+1. Edges to heavy O contribute at most ell. We have the exact finite concentration estimate
    L_UO := sum_{y in U}|L(y) intersect O| <= R+ell+E0,
    E0=D(M^2+t^2+1-s+M+1)+M binom(D,2).
In particular the coefficient of R is ONE, rather than bounding all positive O leave degrees by 2R in addition to the zero-surplus fan edges. This is crucial for the next cancellation.

## Weighted reciprocity without two-class exceptions

For y in U put f_y=z_y-b, eta_y=|N(y) intersect H| in {0,1}, and for h in H put d_h=z_h-t. Write F=sum_U f_y, Htot=e_G(H,U), K=s-t^2-1+ub. The C-row identity at y, expanded by the three original neighbor classes, gives
    sum_{w in N(y) intersect U} f_w
      =K+u f_y-u eta_y+|L(y) intersect O|
       -sum_{h in N(y) intersect H} d_h
       -sum_{x in N(y) intersect (O minus {v})} z_x.
Summing over U and reversing the U-U adjacency sum (symmetry) gives the exact identity
    0=(b-u)F-K|U|+u Htot-L_UO+CH+CO+D0,
    CH=sum_H d_h d_U(h), CO=sum_{O minus {v}} z_x d_U(x),
    D0=sum_U (f_y^2-f_y eta_y)>=0.
The last inequality holds for every integer f_y and eta_y=0 or 1, no restriction to two consecutive surplus values. This removes the bounded-defect hypothesis of the Q=0 proof.

Because H induces a matching, d_U(h)=t+d_h-I-a_h with a_h in {0,1}. Thus CH=(t-I)(ell-K0)+sum_H(d_h^2-d_h a_h)>=(t-I)(ell-K0). Every light O vertex has at most one H-neighbor and no heavy neighbor; hence d_U(x)>=t+z_x and CO>=(t+1)R.

Set
    U0=s-1-t(t+1), A0=(t+1)(s-t^2-1)+K0-b U0.
Exact counting gives
    |U|=tq+U0,
    F=(s-1-t-tb)q+A0-R-ell,
    Htot=(t-I-1)m-K0+ell+(m-a).
Substitute these into the weighted identity, using the concentration estimate and the three nonnegative bounds above. Define
    C0=(b-u)A0-K U0+u(t-I-1)(1-I)-(u+t-I)K0.
The leading coefficient cancels exactly to t-(1+I)u-Q, giving the finite necessary inequality
    [t-(1+I)u-Q]q+2uR+(3u-I-1)ell+u(m-a) <= E0-C0.          (*)
All the displayed terms other than the leading coefficient are nonnegative when u>=1. Thus if Q<t-2u, contradiction for even q satisfying
    q>=max(100(t+1)^5, 12, 6(t+1+M)+3, E0+max(0,-C0|I=0,-C0|I=1)+1).
This is a deliberately conservative explicit threshold, not an optimized asymptotic estimate. The heavy O type has the stronger coefficient t-u-Q. The unmatched-neighbor term in (*) also quantifies the large-matching constraint. No assumed distribution of light surpluses and no assumed matching branch are needed.

## Strict unbounded improvement beyond G21

For r>=4 divisible by four, take t=r^2, u=r, b=t-r, and s0=t+tb+b/2+1, the previously excluded boundary. For s=s0+2j, j>=0, direct substitution gives Q=4rj. Therefore the new strict inequality holds for 0<=j<r/4 (equivalently j<(r-2)/4 for integral j). In addition to the already known j=0 boundary, every j=1,...,r/4-1 is excluded. These s are odd and <=t^2+1. This improves the contiguous conditional edge bound by r/4-1 additional edges beyond the prior boundary, unbounded as r grows. The old Q<0 test excludes no such positive-Q histograms. For fixed t,s,u this is an all-sufficiently-large-even-q statement about actual witnesses. It does not settle all histograms or any universal H2 forbidden order.

## Audit

Exact Python/networkx audit run twice byte-identically: 57 genuine C4-free controls (45 irregular), 100 heavy-C and 9 heavy-O candidates, 236 exact ledgers including 112 positive square defects, six positive-surplus leave-endpoint checks, 109 weighted overlap checks, 107 observed concentration checks, 177280 coefficient checks, 39597 finite exclusion certificates, 43 strict improvements over Q<0 for even t<=80 (including previously known boundary cases), and 124750 positive-Q square-shift checks. Controls include characteristic-two projective polarity graphs and absolute-vertex deletions. No finite audit claims existence or nonexistence of large graphs beyond the proof. Local executable and result hashes: 561389d69893eb26f7e5c032e38e86d26a60ab5f1750b839e0f91acaac1a027d and c304bac80482e5b9fb05aec2aa61199da041ae1698e5a9f13739c7d5011d8fb6.
The final audit clears the denominator in the observed endpoint-threshold test; the replay result is unchanged. The six auxiliary declarations in PositiveFanReciprocity.lean passed pinned checker run 48508580336, job 149020684953; actual receipt is archived in verification/g22/positive-fan-reciprocity-receipt.json. The full graph theorem is mathematical, not yet fully formalized.
