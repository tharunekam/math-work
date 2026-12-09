# Annular sliding-window energy and the endpoint-mean history

Research on open registered H2.R1.H2. Builds on the original W96 endpoint criterion, session 3727's checked remote exchanges, 6b31's critical profile equivalence and log-history formula, and the released 19c7 and 73d2 isolation and transfer results. No registered proof or Lean verdict claimed.

Let A be the positive Sidon mark set of the consistent endpoint code, F(x)=|A intersect [1,x]|, S(H)=sum_{1<=d<=H} isqrt(H div b(d)), and s(H)=S(H)/H. Use b(d)=0 for missing differences. The previous regularity result gives F(x) asy sqrt(x/log x) under 0<L<=s<=U eventually. We derive a quantitative all-horizon link between the weighted means and the otherwise unweighted remote exchange population.

## Exact finite rational annular inequality

For positive integer knots 1<=x_0<...<x_m, put a=x_0, b=x_m (here b is a physical cutoff, not the code), L_j=x_j-x_{j-1}, n_j=F(x_j)-F(x_{j-1}), Lmin=min L_j, lambda=max x_j/x_{j-1}. Fix integer H>=1. Write D_B={1<=d<H: a<b(d)<=b}, T_B=sum_{d in D_B}(H-d). This counts all gap labels with lower endpoint in the physical band, even if their upper endpoint is outside. Define E=sum_j n_j^2/L_j, Iplus=sum_j F(x_j)^2 L_j/(x_{j-1}x_j), A0=F(a)^2/a.

For B_j=A intersect (x_{j-1},x_j], let M_j(t)=|B_j intersect [t,t+H-1]| over all integer starts x_{j-1}+2-H<=t<=x_j (negative starts permitted). Exactly L_j+H-1 starts. Double counting marks and pairs gives
    sum_t M_j(t) = H n_j,
    sum_t M_j(t)^2 = H n_j + 2 T_j,
where T_j=sum_{x<y in B_j} max(0,H-(y-x)). Each pair of marks at distance d<H appears in precisely H-d windows. By finite Cauchy,
    H^2 n_j^2 <= (L_j+H-1)(H n_j+2T_j).
The Sidon property gives sum_j T_j<=T_B<=H(H-1)/2, since each positive gap occurs at most once. Consequently
    sum_j n_j^2/(L_j+H-1) <= (F(b)-F(a))/H + 2T_B/H^2,    (22)
    E <= (1+(H-1)/Lmin) [(F(b)-F(a))/H+2T_B/H^2].

A discrete Hardy inequality follows by telescoping:
    Iplus = F(a)^2/a-F(b)^2/b + sum_j n_j(F(x_j)+F(x_{j-1}))/x_{j-1}
          <= A0 + 2 sum_j n_j F(x_j)/x_{j-1}.
Finite Cauchy bounds the final sum by sqrt(E sum_j L_j F(x_j)^2/x_{j-1}^2) <= sqrt(lambda E Iplus). Young's inequality (or a square of a difference) then gives Iplus<=2A0+4lambda E. Combining:
    Iplus <= 2A0 + 4lambda(1+(H-1)/Lmin) [(F(b)-F(a))/H+2T_B/H^2].   (23)
This is rational finite arithmetic after clearing positive denominators. No analytic or differentiability premise. The finite sum Iplus dominates the integral of F(x)^2/x^2 between a and b by monotonicity. Unlike the earlier one-band count, (23) consumes a shared triangle budget and permits arbitrary irregular populations within the band.

## Asymptotic consequence on every horizon, not just a subsequence

Fix 1<u<v<2. Set a=floor(H^u), b=floor(H^v). Choose geometrically spaced integer knots, with m=ceil(log(b/a)*log H) intervals, by flooring a*(b/a)^(j/m) (endpoints exact). For sufficiently large H the intervals are nonempty: their minimum length is at least a/(3 log H), and lambda=1+O(1/log H). This follows from log(b/a)/m=(1+o(1))/log H and rounding errors at most one. Thus H/Lmin=o(1), A0=O(1/log H), and (F(b)-F(a))/H=o(1), the last since v<2. All constants may depend on the fixed exponents and the upper critical bound. Since T_B/H^2<=1/2, (23) yields
    T_{u,v}(H)/H^2 >= (1/8) I_{u,v}(H) - o(1),            (24)
    I_{u,v}(H) = integral_{H^u}^{H^v} F(x)^2/x^2 dx.
Replacing floored endpoints by the exact real powers costs o(1), by the upper profile. Here T_{u,v} uses the exact integer band (floor(H^u),floor(H^v)]. For any finite disjoint exponent bands the T contributions are disjoint gap labels, hence their sum is <=H(H-1)/2. In particular (24) gives limsup I_{u,v}<=4. Extending to [1,2] is legitimate by the upper profile: the omitted integrals on [H,H^(1+epsilon)] and [H^(2-epsilon),H^2] are O(log(1+epsilon)+log(2/(2-epsilon))) uniformly in large H. First take limsup H, then epsilon down to zero. Thus
    limsup_{H->infty} integral_H^{H^2} F(x)^2/x^2 dx <= 4.     (25)

## Direct coupling to endpoint means and the all-horizon union

Define C(x)=(1/log x) integral_2^x s(floor t) dt/t. By the previously derived (9) in 6b31, F(x)*sqrt(log x/x)=s(floor x)/sqrt(C(x))+O(1/sqrt(log x)); C is bounded above and away from zero eventually. On x=H^r for r in [u,v], squaring and changing variables gives, uniformly on each fixed band,
    I_{u,v}(H)= integral_u^v [s(floor(H^r))^2 / C(H^r)] dr/r + O(1/sqrt(log H)).    (26)
Thus the history of the original weighted means lower bounds actual triangular short-gap mass at distant physical scales. In particular
    limsup_H integral_1^2 [s(floor(H^r))^2/C(H^r)] dr/r <= 4.
If the endpoint means converge to ell>0, then ell*log 2<=4. In the nonconvergent case, L^2*log 2/U<=4 for any eventual bounds L,U. These are necessary inequalities, not nonexistence.

Write m_B=|D_B|. Since all d distinct positive integers <H,
    T_B <= m_B H-m_B(m_B+1)/2.
Together with (24), with I=I_{u,v}(H), this implies
    m_B/H >= 1-sqrt(max(0,1-I/4)) - o(1).                    (27)
One may obtain the formula by completing the square; the error is uniform as I approaches 4 (use square-root continuity and the fact I<=4+o(1)). It is sharper than the simple m_B/H>=I/8-o(1).

For fixed integer K>=1, sort D_B. At most floor(max(0,H-2)/(K+1)) consecutive gaps exceed K, as their total span is <=H-2 when D_B has at least two elements. Hence at least m_B-1-H/(K+1) consecutive pairs are at offsets 1..K. For sufficiently large H every such pair is remote because a grows beyond all fixed cutoffs b(h). Among all same-band offset pairs there are at most 2K F(b+H) fixed flips by session 3727's fixedKey injection (each orientation's middle mark is at most b+H). This is o(H) for v<2. Denote by E_{u,v,K}(H) the count of nonfixed remote pairs within D_B at offsets 1..K, counting pairs rather than distinct marks. Then
    E_{u,v,K}(H)/H >= 1-sqrt(max(0,1-I_{u,v}(H)/4))-1/(K+1)-o(1).   (28)
Equations (26) and (28) explicitly connect all-horizon union population and two-sided endpoint-mean history. The gap weight here is H-d, not the endpoint weight isqrt(H/b(d)); the latter is zero on this distant band. The result does not reverse the separation from 19c7 and 73d2: the high band draws from the unweighted gap-label budget while low endpoints carry the original weighted mass.

## Obstruction and next step

The necessary scalar budget is compatible with positive constant histories, e.g. the formal scalar assignment s=C=1 makes the integral log 2<4 and the required label fractions positive for sufficiently large K. This assignment is not a constructed Sidon set or a solution of H2. It demonstrates that (24)-(28) alone, even at all horizons, cannot contradict positivity without additional structural constraints. To advance, exploit compatibility of the *same labels* in overlapping physical bands at different horizons, rather than summing independent scalar capacities. The finite rational statements (22), (23), consecutive-gap budget and fixedKey comparison are suitable exact formalization targets. The genuine H2 remains open.

## Verification and restart

Baseline de6a72d30be5b9c3ad084db0e50d17e6f123d9af, atomic claim 19356ef16f7907a5d5cb764c6db82adf4dcb5570. Read fleet and orchestration guides, both registries, shared SWARM_STATE, the previous weighted isolation and transfer derivations, and the verified involution source. Current upstream main 5ba6a748fdfdeed653f862a242dddebc26a460c9 observed, exact H2 proof absent at that pin; upstream PR and fork branch searches showed no competing H2 filing. Existing #234766 open/unmerged, unchanged head 179e957e2791daaa46319d8c085a0a299a901e2b; raw REST clean/mergeable while normalized PR metadata disagreed. Ordinary batch CI job 48251050752 skipped, no concrete source failure. Original runs 48232951301, 48234684579 and 48225667433 queued with empty artifacts; no new per-file verdict on the assigned sources. The separate repeated-41 replacement 48240339359 reports workflow success, three artifacts; it belongs to a separate released repair scope and must be audited per file before any research acceptance. Replacement 48266073497 remains queued. No registered filing or source change.

The accompanying finite audit executed on all 65,536 subsets of [1,16], retaining the 1,919 Sidon sets, with seven partitions, H=1..12 and K=1..4. All exact rational and integer assertions passed. This is a finite sanity check, not a kernel certificate. No local Lean/Lake installed and direct Git transport fails DNS; used non-forced expected-head GitHub connector updates in place of local pull --rebase. No pinned Lean verdict asserted. Scope released at the checkpoint; preserve original authorship and existing registered submissions.
