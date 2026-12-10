# Shifted-order surplus dichotomy and many-histogram exclusion

Continuation of shifted_surplus.md at aa132e2655692eb3c7f6c5f60b154bbaf7a71e73, using paired_leave_bound.py and W18's commutator. No claim of novelty against all published extremal theorems.

Fix even t>=2, odd 1<=s<=t^2+1 and even q. Let N=q^2+q+1-t, c=(t+1)(q-t)+s. Suppose a simple C4-free graph has c vertices C of degree q, and the rest O of degree q+1. With h=A1_C, z=h-(t+1)1_O, all z are nonnegative integers (odd-degree O vertices have leave degree 1+z>=1 by the neighborhood matching argument). Put S=sum z, T=sum_C z. The prior exact identities are

    S=(q+t+1)c-(t+1)N=sq+(t+1)(s-t^2-1),
    F=c(c-1)-(2t+1)S-t(t+1)(N-c)-t(N-2c),
    2e_O=F+2tT-sum z^2,

where e_O counts internal O leave edges. F=q^2+O_{t,s}(q). Every such edge either meets an O vertex with positive z or is an isolated leave edge with odd endpoints. Thus e_O<=2S+p, where p is the count of those pairs. The existing pair bound for p>=2 gives (2p)^2+(t-3)(2p)<=(q-2)N, hence e_O=O_{t,s}(q^(3/2)).

## New structural dichotomy

The earlier row identity at w in O is (Az)_w=s-(L1_C)_w+(t+1)z_w. If z_v>s, each original O neighbor w has (t+1)z_w>=z_v-s. There are at least q-t-z_v such neighbors, distinct and not v. Thus

    (q-t-z_v)(z_v-s)<=(t+1)S<=(t+1)sq.

When q-t-z_v<0 the inequality holds automatically. Define M=t+s+4s(t+1). Assume q>=4max(t,s). If z_v<=q/2 then either z_v<=s or the first factor is at least q/4, implying z_v<=M. If z_v>q/2 then the second factor is at least q/4; the bound gives z_v>=q-M. For q>2M these bands are disjoint.

For sufficiently large q there is exactly one heavy vertex (z>=q-M). Two would give sum z^2>=2(q-M)^2>F+2tS, contradicting e_O>=0. Zero would give sum z^2<=MS and 2e_O>=F-MS=q^2-O(q), contradicting e_O=O(q^(3/2)). If the heavy vertex v had an O neighbor w, w would be light, so q-M<=z_v<=(Az)_w<=s+(t+1)M, impossible for large q. Hence every original neighbor of v lies in C. Its surplus H is exactly q for v in C or q-t for v in O. This is an actual-graph structural restriction for every fixed t,s in the range, not just the histograms excluded below.

## Discrete supporting-line obstruction

Let a=floor((s-1)/(t+1))<=t, I=1 if v in C and 0 otherwise, R=S-H, and x=sum of the light surpluses in C. The exact integer inequality u^2>=(2a+1)u-a(a+1) follows from (u-a)(u-a-1)>=0; also u^2>=u. Apply these on the light C and O vertices respectively. The moment identity yields

    2e_O <= F+2tIH-H^2+(2t-2a)x-R+a(a+1)(c-I)
         <= F+2tIH-H^2+(2t-2a-1)R+a(a+1)(c-I).

Here x<=R and a<=t. Substituting the two possible heavy types gives W_C,W_O respectively; W_O-W_C=(t-a)(t-a-1)>=0. Therefore

    0<=W_O=F-(q-t)^2+(2t-2a-1)(S-q+t)+a(a+1)c.

The exact coefficient of q in W_O is

    P(t,s)=(t+1)(a(a+1)-t^2)+2(t-a)(s-1),

and the quadratic coefficient cancels. Thus if P<0, the histogram is impossible for all sufficiently large even q. Boundary P=0 is also excluded if W_O(0)<0. Writing r0=(s-1)/(t+1), f=r0-floor(r0), the coefficient divided by t+1 equals r0-(t-r0)^2-f(1-f). It is increasing piecewise-linear on 0<=r0<t; the zero occurs at t-sqrt(t)+O(1). The last excluded odd s is t^2-t^(3/2)+O(t).

## Exact finite exclusion conditions

Put U=F-(M+4)S. It suffices that

    0<=S<=sq, q>=4max(t,s), q>2M,
    q-M>s+(t+1)M,
    2(q-M)^2>F+2tS,
    U>=4, U^2+(t-3)U>(q-2)N,
    W_O<0.

Zero heavy gives 2p>=U and contradicts the pair bound (the polynomial is increasing above 4 for t>=2); multiple heavy contradict the second moment; one heavy contradicts W_O. All these conditions hold eventually for fixed t,s with P<0.

## Scope and edge consequence

Examples of excluded odd s ranges: t=2 up to 3, t=4 up to 13, t=6 up to 27, t=8 up to 51, t=10 up to 81, t=100 up to 9141. For t>=4 the elementary degree cap (N-1)/(q-1)<q+2 makes the two-degree assumption automatic if min degree>=q. The previous odd-neighborhood matching and handshaking already exclude c<(t+1)(q-t)+1. With s_max the last excluded odd s in the contiguous P<0 range, c>=(t+1)(q-t)+s_max+2, so the previous edge upper bound q(q+1)^2/2-tq+t^2/2 is reduced by (s_max+1)/2. For t=4 this is seven edges. Other histograms, regular graphs and universal forbidden orders remain open.

Local exact audit (Python/networkx) passed on 22 actual graph controls, 11 irregular, 164 supporting-line graph checks, 85900 coefficient checks, 77367 finite exclusions, 3131 integer-square checks, and 28496 dichotomy checks. The complete local audit reproduced its output byte-for-byte; source SHA256 cec6686638171f386e2bd909a8137c769e8cac9ca1127dfdc8174ec3ecc3bc91, result SHA256 c3961b3226fce9d1dbac4d31d05e9272f842449c947ecfa5ee4f6e2675cb9380. These are regression and exact finite parameter tests, not a census of all graphs at large orders.
