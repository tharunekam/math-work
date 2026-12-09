# Exact one-parity star-switch closure, doubled-flow relaxation and persistence

Written mathematics with exact finite replay; not a Lean certificate and not a proof of CofinalSparseWitnesses.

## 1. Actual graph transformation and linear objective

For a square-free G in Q_n fix one vertex parity class X. For T subset X complement the entire incident star at each x in T. Each ambient edge has exactly one endpoint in X, so changes at most once. On a square let x,y be its two corners in X. The two incident bits at either corner are homogeneous 00 or 11, or mixed. A mixed pair always has one retained edge after any switch, so such a square is never empty or full. For homogeneous pairs the original possibilities are 00/00, 00/11 and 11/00.

Build a directed graph A on X with an arc x->y for each square with 00 at x and 11 at y. Build an undirected graph V on X with edge xy for each originally empty square. Two parity-class vertices at distance two determine exactly one geometric square. A switch set T is feasible iff it is forward-closed for A and independent for V: an arc forbids switching x without y, and a vacancy forbids switching both. These are the only ways a full square arises.

Write d(x) for the original degree, c(x)=deg_V(x)+out_A(x)-in_A(x). For feasible T,

    e(G^T)-e(G) = sum_{x in T} (n-2d(x)),
    empty(G)-empty(G^T) = sum_{x in T} c(x).

An old empty square disappears iff exactly one endpoint is switched; independence counts it once. An arc produces a new vacancy exactly when it enters T; no arc leaves T, so their number is the sum of in_A-out_A over T. No other square changes emptiness. Thus for integer price units W=alpha*e-beta*empty, the gain is linear with weight w_x=alpha(n-2d(x))+beta*c(x), also valid with real weights. Total weight on X is alpha(n*2^(n-1)-2e)+2 beta*empty. In normalized units alpha=1/E, beta=lambda/F, E=n2^(n-1), F=binom(n,2)2^(n-2), this is -2 delta+2 lambda v, exactly zero at lambda=delta/v.

In particular the unrestricted price cap B bounds the maximum of this forward-closed independent set objective on either parity side by the graph's price headroom B-(delta-lambda v). This applies to outputs of row contraction and adaptive trees at the same ambient price. It is a different actual transformation, not a relaxation of the directional selector polynomial.

## 2. Half-integral upper certificate by one doubled maximum flow

For each x introduce f_x in [0,1] with f_x<=f_y for arcs and f_x+f_y<=1 for vacancy edges. This is an upper relaxation of feasible switch gain. Its exact optimum is half-integral: for t uniform in (0,1/2), round f_x to 0 below t, 1 above 1-t and 1/2 otherwise. Monotonicity preserves arcs. If a vacancy endpoint rounds to 1 the other is below t and rounds to zero; all other cases satisfy the sum constraint. The expected rounded value is f_x. Thus some half-integral solution attains the optimum.

A single maximum-flow computation gives this relaxation. Make literal nodes y_x,z_x of weights w_x,-w_x. Require y_x->y_y and z_y->z_x for every arc x->y, and y_x->z_y and y_y->z_x for every vacancy xy. A forward-closed set gives binary y,z, and f_x=(y_x+1-z_x)/2 is feasible by adding the two relevant implication inequalities. Conversely a feasible f gives fractional y=f,z=1-f satisfying all implications. Threshold all literal values at one uniform threshold in [0,1]; this preserves implications and expectations. The exact doubled LP optimum therefore equals sum_x w_x plus maximum literal closure weight. Connect a source to positive-weight nodes, negative nodes to a sink with absolute weights, and each implication with capacity greater than the sum of positive weights. A minimum cut cannot break an implication since the all-zero cut already costs that sum. Source-side literals maximize closure weight. This is an upper certificate only on actual one-parity switches.

## 3. Persistence and the frustrated fractional core

Let f be any optimal half-integral label, and s any feasible integer switch vector. Clamp s to f at its fixed (0 or 1) coordinates, leaving half coordinates unchanged, obtaining s'. It is feasible: an arc between fixed and half can only point from 0 to half or half to 1, and for a vacancy fixed 1 forces fixed 0. Fixed-fixed constraints follow f and half-half constraints follow s.

The vector g=f+(s-s')/2 is feasible. For an arc between equal fixed labels use the constraint on s; for different fixed labels their initial gap is one, so moving each toward half cannot invert them. For an arc meeting a half label the other can only move toward half. On a vacancy with two fixed labels g=(f+s)/2; between fixed and half the fixed label must be zero, so g_x<=1/2; two half labels are unchanged. All coordinates stay in [0,1]. Optimality gives w dot (s-s')<=0. Thus clamping cannot worsen any feasible integer solution; some integer maximizer agrees with every fixed label of this particular LP optimum.

Let H be its half-labelled vertices. Fixed labels can be eliminated; the residual LP has all half labels as an optimum. The all-fixed-one subset, setting the half vertices to zero, is feasible. Define a signed undirected constraint graph on H: arc edges require equal gauge bits, vacancy edges opposite gauge bits. If consistent, complement the switch variable at each vertex with gauge bit one. Every constraint becomes an ordinary implication (possibly reversed); vacancy constraints do so because exactly one endpoint is complemented. The residual relaxation is now an ordinary closure polytope; threshold rounding gives an integral optimum. Consequently a strict LP-to-integer gap forces a frustrated signed cycle entirely in H, hence a vacancy edge there. With L the LP gain, I the integer gain and F_1 the weight sum on fixed-one vertices, I>=F_1 and L=F_1+(1/2)sum_H w_x, so

    sum_H w_x >= 2(L-I).

If I<=headroom and L>headroom, every optimal half-integral label has a frustrated core carrying total switch weight at least 2(L-headroom). This is a necessary obstruction for the price problem. It does not assert that cores of near-optimal row contractions are gaugeable, or that their positive weight is bounded by a small multiple of vacancies. Controlling those cores is the remaining step in this route.

## 4. Exact replay

The companion script exhausts all 2,902 square-free labelled Q3 masks, includes deterministic greedy Q4 graphs and single-edge deletions, and includes the existing Q5 55-edge/one-vacancy witness and another greedy Q5 graph. It independently toggles literal edge masks and counts squares for all Q3/Q4 switches and sampled plus all feasible Q5 switches. It exhausts the integer switch constraints also in Q5, enumerates feasible half-integral labels through Q4, computes a separate doubled integral max flow, checks persistent clamping for every feasible integer label and checks the signed-gauge gap condition. Prices are edge-only, arbitrary positive vacancy price, and the exact ratio price on eligible inputs. All arithmetic is integer. Local connector-side JS replay result is stored separately; an immutable branch-triggered replay is required. No unrestricted maximum or asymptotic claim is inferred; no 683-edge witness, exact root proof or kernel certificate is claimed.
