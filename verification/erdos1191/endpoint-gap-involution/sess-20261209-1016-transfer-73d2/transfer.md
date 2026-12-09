# Uniform untruncated endpoint transfer across horizons

Research for the open H2.R1.H2 only, building on W96's endpoint criterion, session 3727's 31 verified research theorems, 6b31's regular profile, and 19c7's weighted isolation. No registered theorem or stock checker verdict claimed.

Let A be the positive Sidon marks, F(X)=|A∩[1,X]|, b the consistent endpoint code, and w_N(x)=floor(sqrt(N/x)) for x>0, w_N(0)=0. For a subset E of [1,H], define P_E(N)=sum_{d in E} w_N(b(d)), M_E=sum_{d in E,b(d)>0} b(d)^(-1/2), C_E(t)=|{d in E:0<b(d)<=t}|. Write S(H)=P_[1,H](H). E may depend on H, N or any other parameters. Every positive endpoint supplies distinct marks b(d),b(d)+d, so
    C_E(t) <= min(H, binom(F(t+H),2)).
Under the exact two-sided endpoint means, 6b31 establishes F(x) asy sqrt(x/log x). In particular there is a constant B>0 such that for sufficiently large H and every t>=H,
    C_E(t) <= min(H, B t/log H).                           (17)
Indeed t+H<=2t and log(t+H)>=log H. This uses only the upper regular profile.

## Uniform approximation in total mass

For every N>=H, 0<=b^(-1/2)-w_N(b)/sqrt(N)<=min(H^(-1/2),b^(-1/2)) if b>0. The missing-label term is zero. Each right-hand term equals the integral of (1/2)t^(-3/2) from max(H,b) to infinity. Summing the finite set E gives the exact layer identity
    sum_{d in E,b(d)>0} min(H^(-1/2),b(d)^(-1/2))
      = (1/2) integral_H^infty C_E(t)t^(-3/2) dt.          (18)
Let beta=B/log H<=1. By (17), split the integral at H/beta. The first part is beta(sqrt(H/beta)-sqrt(H)), the second H/sqrt(H/beta). Thus
    0 <= M_E-P_E(N)/sqrt(N) <= 2sqrt(beta H)-beta sqrt(H)
                            <= 2sqrt(B H/log H).            (19)
In particular uniformly over arbitrary subsets E of [1,H] AND every N>=H,
    |P_E(N)/sqrt(N)-P_E(H)/sqrt(H)| <= 2sqrt(B H/log H).
Both approximations are below the same M_E and each lies within the common error, so no factor two is needed. No nesting assumption on E across horizons. For E=[1,H], M_E/sqrt(H)=S(H)/H+O(1/sqrt(log H)). Consequently the original two-sided bounds are equivalent (assuming the upper regular profile, which follows in the forward direction) to M_[1,H] asy sqrt(H). This is not a proof of the reverse implication without the upper profile.

The sum in (19) is an l1 error bound between the two finite measures on labels [1,H], so all selections and bounded test functions are covered at once. In particular the entire exchange closure and isolated low-label population from 19c7 transfer to the untruncated measure and EVERY larger weight horizon without constants depending on that horizon. For K(H)=o(log H), let C_K be the all-horizon superlinear exchange closure, and G_H the isolated low-label set from (16) of 19c7. Then
    M_{C_K cap [1,H]} = O(sqrt(H) (K(H)/log H + 1/sqrt(log H))),
    M_{G_H} = M_[1,H] - o(sqrt(H)).
For any N>=H the corresponding P_E(N)/sqrt(NH) bounds hold uniformly. This is a cross-scale separation, not a contradiction. In particular no choice of a later observation horizon can turn the earlier high-band label closure into a non-negligible fraction of the original weighted prefix. The union-density hypothesis counts labels, not weighted measure.

## Finite integer formulation for Lean

Assume H,m,q positive integers and the finite counting condition m^2 C_E(t)<=t for every integer t>=H. Only t=H and the endpoint jump locations need testing. Put N=q^2 H and D_E=P_E(q^2 H)-q P_E(H). Then
    0 <= D_E,   m D_E <= 4 q H.                             (20)
Proof: for b<=H, q w_H(b)<=w_N(b)<=q w_H(b)+q-1, by the integer square-root definition (for b=0 both zero). These differences contribute <=(q-1)C_E(H)<=(q-1)H/m^2. For b>H, w_H(b)=0. Exact layer counting gives
    sum_{d in E,b(d)>H} w_N(b(d))
      = sum_{t=1}^{q-1} |{d in E : H<b(d), b(d)t^2<=q^2 H}|
      <= sum_{t=1}^{q-1} min(H, floor(q^2 H/(m^2 t^2))).
The count bound applies when floor(N/t^2)>=H (otherwise the summand is zero). If q<m, use sum_{t>=1}1/t^2<=2, obtaining a tail <=2q^2 H/m^2<=2qH/m. If q>=m set J=floor(q/m)>=1. For t<=J the sum is <=HJ<=qH/m. For t>J use sum_{t>J}1/t^2<=1/J and J>=q/(2m), giving <=2qH/m. Adding the rounding part proves (20), using only finite sums and rational arithmetic. The two series bounds follow from 1/t^2<=1/(t-1)-1/t for t>=2, so the proof requires no infinite series formalization. Under the regular profile choose m=floor(sqrt(log H/B)) (large H) to obtain the uniform O(qH/sqrt(log H)) scaled integer error. This finite statement is a direct improvement to the one-sided coarse scaling inequality (10) of session 19c7.

## Critical gap energy (all-horizon log identity)

Write M(x)=M_[1,floor x], s(x)=S(floor x)/floor x for x>=1. Define
    J(H)=sum_{1<=d<=H,b(d)>0} 1/sqrt(d b(d)).
Abel summation at integer H gives exactly
    J(H)=M(H)/sqrt(H)+(1/2) integral_1^H M(t)t^(-3/2) dt.
By (19) and boundedness, M(t)=sqrt(t)(s(t)+O(1/sqrt(log t))) for large t, since floor t differs by <1. Thus
    J(H)=(1/2) integral_2^H s(t) dt/t + O(sqrt(log H)).       (21)
It follows that J(H) asy log H. The superlinear labels b(d)>=d contribute only O(sqrt(log H)): for d in (Y/2,Y] and b(d)>=d, the weight b(d)^(-1/2) <=sqrt(2) min(Y^(-1/2),b(d)^(-1/2)). Equation (18) with H=Y bounds their untruncated mass by O(sqrt(Y/log Y)). Multiplying by d^(-1/2)<=sqrt(2/Y) gives O(1/sqrt(log Y)) per dyadic shell, then sum O(sqrt(log H)). Consequently the logarithmic critical gap energy is carried by sublinear lower endpoints, even without a weight horizon. This is consistent with the earlier weighted shell distribution and W96's square-window identity, not an exclusion of regular critical Sidon growth.

## Audit / restart

Baseline 0cc20aeb056aeb2897e4ad55c59326939e5946ba, scope claim 99300dbefe8957be23e8bb138553e87d41b429dd. Both control registries, the fleet guide, orchestration guide, shared SWARM_STATE and prior W96 criterion were read. Upstream main observed 6c0fe443922373a8f70fb4237b86da36634305e4; exact H2 proof path absent there (404); existing PR #234766 open/unmerged, fork branch search and open PR search performed. Existing authors and receipts unchanged. Hosted 48232951301, 48234684579, 48225667433 queued with empty artifacts. No new verdict or duplicate filing. No changes to Erdős 1052.

The exact finite sanity audit checks the integer formulation (20), layer identity and subset selection on all Sidon subsets of [1,16] and their translations/dilations; see audit.js and audit.json. Finite tests are not universal proof certificates. No Lean/Lake installed; direct git transport fails DNS. Atomic expected-head non-forced connector updates are used for claim and checkpoint, rather than local pull --rebase. No pinned Lean compilation is asserted.

Next formalize (20) using finite layer double counting, square-root inequalities and telescoping rational reciprocal squares. The open H2 still requires a quantitative link from positive all-horizon high-label population to the sublinear critical gap energy; the uniform transfer demonstrates why merely moving the weight horizon cannot provide it. Release this exact scope and preserve the previous accepted pair's existing publication.
