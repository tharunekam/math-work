# Hub-fan packing and the split-surplus matching dichotomy (G21)

Continuation of heavy_neighborhood.md and surplus_dichotomy.md, retaining paired_leave_bound.py and W103 attribution. This is an actual-graph structural result, not a new unconditional histogram exclusion or a solution of the H2 root.

## General exact fan ledger

In any finite simple C4-free graph let L be the zero-codegree leave. Fix v, H=N(v), m=|H|, T=L(v), T'=T minus H, a=2e_G(H). The graph induced on H is a matching, since a two-edge path inside H creates a C4 through v. Its matched vertices are exactly H minus T. There are no original edges between H and T. The blocks B_h=N(h) minus {v}, for h in H, are disjoint and partition V minus ({v} union T). For x in B_h minus H, put lambda(x)=|L(x) intersect H|. Counting its neighbors in the disjoint B_j by codegrees with j gives

    |N(x) intersect T'| = d(x)-m+lambda(x)-1_{h in T}.

Here x is not adjacent v and its unique H-neighbor is h. For any distinct x,x' in B_h, their neighborhoods in T' are disjoint, since they already share h. The exact ledger is

    sum_{x in B_h minus H} (d(x)-m+lambda(x)-1_{h in T})
       = |T'|-|L(h) intersect T'|.                              (1)

Indeed every y in T' having a common neighbor with h has exactly one such neighbor, which is neither v (y outside H) nor in H (no H-T edges). This works for all original and leave degrees, with no regularity assumption. For k-regular G, the sum of lambda over B_h minus H is at most |T'| for every matched h.

Let J_h be the odd-original-degree vertices x (other than v) with unique leave neighbor h. The odd-neighborhood matching implies x is adjacent h: an odd original neighborhood has an unpaired vertex, giving a nontriangle edge, whose other endpoint must be the unique leave neighbor. Thus x is outside H (otherwise x,h share v) and belongs to B_h. With lambda(x)=1, (1) implies the weighted fan packing inequality

    sum_{x in J_h}(d(x)-m+1-1_{h in T}) <= |T'|.               (2)

Unlike a private-pair bound, these leaf vertices can all attach to one high-degree leave hub.

## Shifted two-degree case

Let q,t be even, t>=2, N=q^2+q+1-t, degrees q or q+1, C the degree-q class, O its complement, c=|C|=(t+1)(q-t)+s, odd 1<=s<=t^2+1. Let z=A1_C-(t+1)1_O. The previous results give z>=0, S=sum z=sq+(t+1)(s-t^2-1)<=sq, and, for q>=100(t+1)^5, a unique heavy vertex v with H=N(v) contained in C and all other z<=M=t+s+4s(t+1). Put I=1_{v in C}, H0=z_v=q-t(1-I), m=q+1-I, R=sum_{x in O minus {v}}z_x, ell=|L(v) intersect O|. The leave count gives |T|=(1+I)q+1-I-t, so

    |T'|=Iq-t+a.                                               (3)

For heavy O, a>=t. If r_h counts zero-surplus O vertices with sole leave neighbor h, then every such x has odd degree q+1 and leave degree 1. For matched h, (2) yields (1+I)r_h<=Iq-t+a. The C-row identity

    (Az)_h=s-t^2-1+t z_h+|L(h) intersect O|

and the heavy contribution H0 show r_h>=q-D-b_h, where b_h counts positive light O leave neighbors of h and D=tM+s+t(1-I)-t^2-1. The heavy vertex is not a leave neighbor of matched h. Each positive light O vertex has total leave degree 1+z<=2z, so sum_{matched h} b_h<=2R. Summation, with C0=(1+I)D-t, gives

    a(q-a-C0) <= 2(1+I)R.                                     (4)

For q>=4 max(C0,0), if a<=q/2 then a q<=8(1+I)R (since q-a-C0>=q/4); if a>q/2 then q(q-a-C0)<=4(1+I)R (also true if q-a-C0<0). Thus a<=16s on the small branch, or q-a<=C0+8s on the large branch. This forces bounded or almost-full matching for fixed t,s.

Use the previous exact split ledger with 0<=b<t, u=t-b and Q=t(t+1)+tu^2+(2(s-1)-2t^2-3t)u. It gives 2uR<=W'_I(q)=Qq+W'_I(0), and hence

    u a(q-a-C0) <= (1+I)(Qq+W'_I(0)).                         (5)

On the small branch, u a<=(1+I)Q whenever q>u(16s)(16s+max(C0,0))+2|W'_I(0)|: a violating integer gap is at least one, and moving the q term bounds q by the displayed threshold. Thus for sufficiently large q, heavy O with Q<ut must be on the large branch, whereas heavy C with Q<u must either have a=0 or be on the large branch.

### Uniform square-shift window

Let r>=4 divisible by 4, t=r^2, b=t-r, u=r, s0=t^2+3t/2-(t+1)r+r/2+1. For s=s0+2j with 0<=j<t/4, Q/u=4j and s<=t^2+1. Set d=t+1. The previous bounds give M<=5d^3, C0<=5(1+I)d^4 (use s<=t^2+1), W'_I(0)<=12d^4. Already at q>=100d^5 we have q>=4 max(C0,0) and R/q<=2j+6d^4/(rq)<t/2. Thus a<=4(1+I)t on the small branch. Dividing (5) by r, a>(1+I)4j would imply

    q <= a(a+C0)+(1+I)W'_I(0)/r <=80d^5+64d^2+6d^4<100d^5,

a contradiction. Therefore a<=(1+I)4j on the small branch, uniformly. Heavy O has a>=t>4j and hence must be on the large branch. Heavy C at j=0 has a=0 or is on the large branch, and at j>0 has a<=8j on the small branch. There are t/4-1 further odd histograms above s0 in this window. These are structural restrictions, not additional unconditional exclusions.

## Boundary: sharp unmatched counts

At j=0, Q=0 and s0-1=t+tb+b/2. By the preceding ledger,

    2e_O+Delta+2r(R+ell)<=W_*=r(3r^3+6r^2-3r+2)/4<=2t^2.

Delta is the earlier split supporting-line defect at t on H, b on other light C, zero on light O. Thus R+ell<=t^2, Delta<=2t^2. On the large branch a>=q-10(t+1)^4-1. Put U=m-a. The following hold uniformly for q>=100(t+1)^5.

Heavy O: for any light O vertex x with z=0, x is not a leave neighbor of v because its unique odd-degree leave neighbor must be original and v has no O neighbors. It has a unique H-neighbor h. If x is adjacent to y in T', then d(x)=m and the pointwise fan ledger forces lambda(x)=1 and h notin T, so L(x)={h}. Each y in T' intersect C has at most one such neighbor per matched h (otherwise y,h share two common neighbors). Light positive O vertices have at most t+1+z <=(t+2)z C-neighbors. Consequently the exact aggregate inequality

    |T' intersect C|(q-a)<=sum_{y in T' intersect C}z_y+(t+2)R

holds. By (3), |T' intersect C|>=q-12(t+1)^4. At most Delta/2+(t+2)R<=(t+1)^3 vertices there have z outside {b,b+1} or touch a positive light O vertex. Choose one y avoiding them. Its q-z_y O-neighbors inject into the a matched hubs, so q-b-1<=a. Since U=q+1-a is odd and b is even, U<=b+1.

Heavy C: if a=0 no further claim. On the large branch the number of h in H with z_h!=t is <=Delta+ell: sum_H(z_h-t)=ell-K, K=t^2+1-s>0, and negative deviations contribute at least twice their absolute sum to Delta. Exclude matched h if its surplus or its partner's is not t, if it touches a C vertex outside H union {v} with z outside {b,b+1}, or if it has a positive O leave neighbor. There are at most 2(Delta+ell)+Delta/2+2R<=9t^2 such hubs: each exceptional outside C vertex touches at most one H, positive O leave incidences <=2R. This is smaller than a at the threshold. For a generic matched h, its t C-neighbors include v of surplus q, its partner of surplus t, and t-2 others of surplus >=b. Hence r_h>=q+t+(t-2)b-s+1=q-5b/2. From (2)-(3), 2r_h<=q-t+a=2q-t-U. Thus U<=5b-t.

## Leave geometry

At fixed boundary shift r, heavy O or heavy C with a=0 forces a set T' of size q-O_r(1) on which the leave is complete except O_r(q) missing edges. In the heavy C large branch, |T'|=2q-O_r(1) and leave density tends to 1/2. To see this, covered pairs of T' are counted exactly by sum_x binom(|N(x) intersect T'|,2). The heavy vertex contributes zero. Light C contributes O_r(q) since its count is <=z_x+ell; positive light O contributes O_r(1) since its count <=2+z_x and R is bounded. Zero-surplus O vertices have unique H-neighbor and their T' count is <=1 in the first two cases (pointwise fan ledger). In the heavy C large branch, each matched h has r_h>=q-O_r(1) by the C-row bound. These sets are disjoint, covering all but O_r(q) vertices, and each such O vertex has exactly two T' neighbors; the other O vertices contribute at most one covered pair each. Covered pairs then number q^2+O_r(q) out of 2q^2+O_r(q) pairs. The claimed density follows.

These arguments preserve the earlier degree-histogram, rounded-cut and private-pair results. They do not exclude all histograms or all regular graphs at H2 orders, and are not a canonical prize proof. HubFan.lean formalizes the set-cardinality fan argument and five scalar consequences; full graph-level hypotheses and boundary proof are mathematical rather than all formalized in Lean.
