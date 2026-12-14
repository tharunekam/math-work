# Weighted cross-extreme mixing beyond paired far slots (G26)

This is an original graph capacity condition for the triangle-free edge subgraph B and the triangle-covered subgraph C, not a repeated scalar optimization alone. It extends the paired-slot theorem at 59a5df38 and the earlier G26 far-neighborhood caps. Root open.

## Weighted mixing constraint at every fixed offset

Use actual C4-free graphs at N=(d+j)^2+floor((d+j)/2)+eta. Retain t_v=clipped b_v/d in [0,1], where b_v counts original edges in no triangle; beta=2j+3/2, alpha=lim mean surplus r_v, tau=lim mean t_v, kappa=lim tr L³/(Nd²). Fix any threshold 0<a<1 and define pointwise weights
  u_v=(a-t_v)_+/a, v_v=(t_v-a)_+/(1-a).
Here v_v denotes a weight, not a new graph vertex. Both lie in [0,1]. Use P=lim mean (t-a)_+, Q=lim mean (a-t)_+, V_+=lim mean (t-a)_+², V_-=lim mean (a-t)_+². Take subsequences for bounded moments if needed.

The exact finite weighted edge-split inequality is
  u^T A v <= u^T B 1 + 1^T C v
because A=B+C, both nonnegative, and u,v have entries at most one. The established centered adjacency norm bound gives
  u^T A v/(Nd)= (mean u)(mean v)+O_j(d^(-1/2))
uniformly for bounded u,v: decompose into mean plus perpendicular to 1, bound the centered part by ||A|| on the centered inputs, and use g_v=d+O_j(1) for the linear terms. On the right, normalized B and C degrees are t_v+O_j(1/d) and 1-t_v+O_j(1/d). Taking limits yields
  P Q+(1-a)V_-+a V_+ <= a(1-a)(P+Q).               (X)
This applies to both regular and irregular witnesses at every fixed offset, and any fixed threshold. No independence assumption on the original edge subgraphs is used.

Interpretation: large low-t and high-t populations cannot both be isolated from each other, because all original edges between them must be either in B or C. The old separate moment bounds did not charge this cross-extreme capacity.

## Stronger central-incidence cap at regular nearest bands

For alpha=0,j=0 take a=1/2. Put Delta=tau-1/2, A0=lim mean|t-1/2|, V=lim mean(t-1/2)^2. (A0 is a scalar, not the adjacency matrix.) Then P+Q=A0, P-Q=Delta, V_++V_-=V. By (X),
  2V <= A0-A0²+Delta².                              (X1)
The earlier independent slot bound and the new paired-slot mixed-wedge debit respectively give
  kappa+Delta <= 1+V-A0,
  kappa+Delta <= 3/4+2V.
Using (X1), we have two necessary upper planes
  kappa+Delta <= 1-A0/2-A0²/2+Delta²/2,
  kappa+Delta <= 3/4+A0-A0²+Delta².
Over 0<=A0<=1/2 the first decreases and the second increases. Their crossing is R=(3-sqrt(7+4Delta²))/2, lying in [0,1/2] for |Delta|<=1/2. For A0<=R use the second at R, otherwise the first at R. The common value is sqrt(7+4Delta²)-7/4. Thus the new graph theorem is
  kappa <= sqrt(7+4(tau-1/2)²)-7/4-(tau-1/2).        (X2)
It holds for all tau, and strictly improves the paired-slot cap 17/12-tau for |Delta|<1/6. For outside that interval the older fractional envelope is at least as strong; keep their minimum and the earlier mixing debit. In particular at tau=1/2:
  kappa <= sqrt(7)-7/4 = 0.895751311...,
versus the paired-slot cap 11/12=0.916666..., and the prior fractional cap 1. The exact scalar profile tau=1/2, kappa=9/10 passes those caps but fails (X2). This is not a graph realization or a statement about all historical constraints. The proof is graph-specific through (X).

## Central-incidence improvement at every interior residue

Now let a=frac(beta-alpha), K=floor(beta-alpha), H=K-alpha, M=max(a,1-a), m=1-M. Suppose 0<a<1 and tau=a; P=Q, let A0=P+Q and V=V_++V_-. From (X), using min(a,1-a)=m,
  m V <= m M A0 - A0²/4.
Also 0<=A0<=2mM by the chord bound on |t-a| and mean t=a.
The two earlier caps give
  kappa <= H+V-A0,
  kappa <= H-mM+2V.
After substituting the V upper bound, optimize the decreasing first and increasing second on A0 in [0,2mM]. The crossing is
  R=2m*(1+M-sqrt(1+M+M²)),
which satisfies 0<R<=2mM and R²=4m*((1+M)R-mM). Both upper bounds agree there, giving
  kappa <= H+mM-2R.                                 (X3)
Compared to the preceding paired-slot cap at tau=a (H-m²M/(1+M)), this is strictly stronger for every interior residue: R>mM/(1+M) follows from the displayed root identity and R>0, and the new debit 2R-mM=m R+R²/(4m)>m²M/(1+M). At a=1/2 this is exactly (X2) at tau=1/2. The general formula uses no assumption of regularity beyond the fixed-offset near-regularity already proved by row counting.

## Exact audit and scope

Two local byte-identical Python executions on 167 actual C4-free controls (114 irregular, overlapping paired-slot sample). 835 weighted finite graph ledgers and centered mixing checks; 357 ledgers with both low and high populations, 90 strict edge-split inequalities. Includes 12 actual small near-band executions with repeats. Finite discrepancy retained; no claim these small graphs obey the limiting constraint without error. Exact rational scalar controls: 10201 half-threshold optimization checks; 10050 general central optimization checks and strict comparisons; no numerical square root required. Source SHA256 5964faf30d94076c0165c285f9a1e2b158113d0e9f76f635b8b0c7e296ff9f54, output SHA256 5a3d97e2afec30a45dd22b855489b6b02e0d6115b711347f1028c7e5b3c1da8b. Local attachments use the prior audit helper for graph generators; not claimed remote byte archive.
The Lean auxiliaries address the weighted edge split, moment debit and real-domain optimization (including the radical bound). Graph extraction and limiting transfer remain mathematical; no universal forbidden orders follow. W103 rounded-cut attribution retained.
