# Degree-class low-leave spectral capture and signed triangle debit

G27 continuation. This extends the previous **high_mean_fourth.md** (G26, d96f6382cd879f7d8b44fde8f18bb520374742f4), whose centered clipped cross-block fourth moment and 5/6 concentration at saturated mean are retained, not claimed again as new. The new ingredients are (i) a degree-class-local centered leave residual giving a quantitative spectral-tail cap without global mean saturation, (ii) its signed cubic triangle-incidence consequence, including a strict cap *away from* saturation, and (iii) an exact finite spectral multiplicity and signed cubic bound for arbitrary same-degree isolated leave subsets. This is not the prize root.

## Setup and finite exact result

For an actual finite simple C4-free graph, A is its adjacency, g_v its degrees, L the leave adjacency (zero common neighbors on distinct pairs), ell_v its leave degrees, b_v its original triangle-free degrees. We use A²=J+diag(g-1)-L (W18's earlier identity). Let H be any subset of common original degree D, h=|H|>=2, T=V-H, X=A[T,H], s=D-1, P the orthogonal projection onto vectors supported on H with sum zero (also use P for its H-by-H matrix), and W=ker(A²-sI).

The exact centered identity is
    (A²-sI)P = -LP,
    ||LP||_F² = sum_{i in H} ell_i - ||L 1_H||²/h.
The first follows columnwise from the degree identity and J P=0. The second is the orthogonal decomposition of the H-coordinate projection into P and the rank-one projection onto 1_H.

If every member of H is isolated in L, U=range(P) lies in W. Since A commutes with A², A U also lies in W. The projection of U+A U onto the T coordinates is the range of XP; U has dimension h-1 and is contained in the kernel of that projection. Hence the exact multiplicity of the squared eigenvalue s satisfies
    m_s >= h-1+rank(XP).
Writing R=P X^t X P, rank(XP)=rank(R), and the nonnegative eigenvalues of R give rank(R)>= (tr R)^2/tr(R²) whenever R is nonzero. This improves the direct zero-row h-1 dimension bound and is exact on the checked odd-prime polarity controls (see local audit). No regularity of the ambient graph or of H is used.

A new finite signed cubic restriction: write gbar=tr(A²)/N, assume gbar²>s>=0, m0=h-1+rank(XP). Define
    E0=tr(A^4)-2s tr(A²)+Ns²-(gbar²-s)²,
    R0=tr(A²)-gbar²-m0*s,
    B0=max(0,gbar*(gbar²-s)-tr(A³)).
Then B0²<=E0*R0. Indeed the principal eigenvalue lambda>=gbar, and the functions t², (t²-s)², t(t²-s) are increasing for t>=gbar. The principal root is not in W. Remove it and the whole squared-s eigenspace; the sum of mu(mu²-s) on the remainder is tr(A³)-lambda(lambda²-s). If B0>0 its absolute value is at least B0, while Cauchy bounds its square by the remaining second moment times the remaining shifted-square energy. The removed m_s roots have squared magnitude s and zero shifted-square energy. This gives the inequality also when B0=0, since the moment upper bounds are nonnegative. The traces are actual graph counts: tr A²=sum g, tr A³=sum(g-b), tr A^4=2 sum g²-sum g. The last uses the binary off-diagonal codegrees.

## Quantitative fixed-offset result

Fix j>=0 and eta in {0,1}. Consider a sequence of actual C4-free graphs, minimum degree d tending to infinity, with
    N=(d+j)^2+floor((d+j)/2)+eta = d²+(beta-1)d+O(1), beta=2j+3/2.
Use u_v=g_v-d, alpha=lim mean u, tau=lim sum b_v/(Nd). Subsequences are understood if needed. The local degree ledger g_v(d-1)<=N-1 gives u_v bounded in terms of j; ell_v<=N-1-d(d-1)=O_j(d). For centered x, ||Ax||²<=max_v(g_v-1+ell_v)||x||² by -x^t Lx<=sum ell_v x_v². In particular for any set S of density z, the vector A 1_S has mean-square error O_j(d) per vertex from z d. The same bound applies to A(u-alpha_d 1) where alpha_d is the finite mean surplus. We retain the earlier centered mixing attribution.

Let H be **any** subsets of common original degree D=d+r (fixed integer r), with density z in (0,1), and put a=beta-r-alpha. Then a>=0 and
    sum_H ell_v/(Nd) -> z a.
Indeed ell_v=N-1-(d+r)(d-1)-(Au)_v on H; the average of (Au)_v/d over H tends to alpha by the centered norm bound. This need not be the full high class and need not have global mean saturation.

Fix gamma>0, s=d+r-1, and let Q be the orthogonal spectral projection onto adjacency roots with (mu²-s)²/d>=gamma, including the principal if appropriate. From the centered identity, using the spectral decomposition of A²-sI,
    tr(Q P_H) <= 1+sum_H ell_v/(gamma d).
Consequently limsup tr(Q P_H)/N <= b=z a/gamma. This is the new local quantitative capture input. It also applies to positive leave degrees and does not require actual zero rows.

The raw energy budget over the nonprincipal spectrum is
    limsup sum (mu²-s)²/(Nd) <= K=beta-2alpha.
For completeness: tr(A^4)=2sum g²-sum g and bounded u imply the total shifted-square trace is Nd²+(2alpha_d-1)Nd+O_j(N). Rayleigh gives lambda>=d+alpha_d, hence its energy is at least d^4+(4alpha_d-2)d³+O_j(d²). Subtraction and N=d²+(beta-1)d+O(1) give the stated bound. In particular K>=0.

We now use and extend G26's centered clipped cross-block fourth moment. Set B equal to A with principal eigenvalue zero and every other root clipped into [-sqrt(d),sqrt(d)], and C=P_T B P_H/sqrt(d). Then ||B||op<=sqrt(d), Q commutes with B, and
    ||Q C||_F <= ||Q B P_H||_F/sqrt(d)+||Q P_H B P_H||_F/sqrt(d)
              <= 2 ||Q P_H||_F.
The centered rectangular fourth moment is recalled with proof: for X=A[T,H], off-diagonal entries of X^t X are binary, so tr((X^t X)^2)=sum_{i in H}deg_T(i)^2+sum_{v in T}deg_H(v)(deg_H(v)-1). Put q=z(1-z). Centered mixing implies this tends to q after division by Nd², and ||X||_F²/(Nd)->q. Let Y=X-(d/N)1_T1_H^t. The subtracted rank-one term has operator norm O(d); Y has operator norm O_j(sqrt(d)), by the centered adjacency bound applied to A-dJ/N. Each mixed quartic trace containing both terms is bounded by O_j(d^(7/2)) since it has rank at most one and at most three rank-one factors. The pure rank-one term contributes q² in the normalized fourth trace. Therefore tr((Y^tY)^2)/(Nd²)->q(1-q) and ||Y||_F²/(Nd)->q.

The energy bound implies ||B-(A-lambda E_1)||_F²=O_j(N) by (|mu|-sqrt(d))² <= (mu²-d)²/d (fixed shift s-d changes the latter budget only by O_j(N) in unnormalized f energy; alternatively repeat the energy expansion with s=d). Since ||lambda E_1-dJ/N||_F=O_j(d), we have ||C-Y/sqrt(d)||_F=o(sqrt(N)). Both scaled operators have bounded operator norm, so the squared Gram Frobenius traces differ by o(N). Thus
    ||C||_F²/N -> q,   tr((CC^t)^2)/N -> q(1-q).

Let E=I-Q. Then tr(E CC^t)/N has liminf at least (q-4b)_+. Since C has range in T and P_T E P_T is a positive contraction, Hilbert-Schmidt Cauchy gives
    tr(E CC^t)^2 <= tr(P_T E P_T) tr((CC^t)^2).
Thus the good spectral mass in T has liminf at least (q-4b)_+²/[q(1-q)], while its mass in H is at least z-b. Adding the traces gives the quantitative spectral tail theorem
    limsup rank(Q)/N <= M_gamma
    M_gamma = min(1, 1-z+z*a/gamma-(q-4*z*a/gamma)_+²/[q(1-q)]).
The expression inside min is nonnegative because it is increasing in b>=0 and at b=0 equals (1-z)^3/(1-q). These are actual graph restrictions at every fixed offset, not assumed eigenvalue distributions. At a=0 it specializes to G26's concentration in the saturated case, but also holds for a low-leave degree class at a non-saturated fixed offset. A positive-density asymptotically low-leave class also forces alpha=beta-r, hence a half-integer mean surplus at these orders.

## New signed triangle debit

Since tr A=0, the nonprincipal signed cubic sum obeys
    sum_{mu nonprincipal} mu(mu²-s)/(Nd) -> -tau.
Indeed tr A³=sum(g-b) and lambda(lambda²-s)/(Nd)->1, since d<=lambda<=d+O_j(1). On the good band, |mu|/sqrt(d)<=1+o(1) and |mu²-s|/sqrt(d)<sqrt(gamma); its normalized absolute signed sum is at most sqrt(gamma)+o(1). On the bad nonprincipal band Cauchy gives absolute sum at most sqrt(K M_gamma)+o(1) in limsup: its normalized second moment sum mu²/(Nd) differs from its mass by o(1) by the raw energy budget and Cauchy, since s=d+O(1). Therefore for every gamma>0,
    tau <= sqrt(gamma)+sqrt(K M_gamma).
In particular when a=0, let gamma decrease to zero after taking the graph-sequence limit:
    tau² <= (beta-2alpha)*(1-z)^3/(1-z+z²).

## Nearest bands, including non-saturation

For j=0 and sufficiently large d, all degrees are d or d+1. Let p=lim density of degree d+1; alpha=p. When p>0, use H as the higher-degree class, r=1, z=p, a=1/2-p>=0. Thus p<=1/2. At p=1/2, the inherited 5/6 concentration now gives the signed restriction
    tau²<=1/12, i.e. tau<=1/sqrt(12)=0.288675... .
Since high-class leave degree is o(d) on average and b_v<=ell_v, low-class mean triangle-free fraction is at most 1/sqrt(3). These are mean incidence bounds, not the earlier G24 uniform-low lower-bound exclusion.

More importantly the local capture theorem works *away* from saturation. Uniformly on p in [4999/10000,1/2], take gamma=1/100. Then q>=2499/10000, q<=1/4, b=p*a/gamma<=1/200, q-4b>=2299/10000, and q(1-q)<=3/16. Hence
    M_gamma <= 1-4999/10000+1/200-(2299/10000)^2/(3/16) < 9/40.
Since K<=2501/5000, we obtain tau<11/25=0.44 using (17/50)^2>(9/40)*(2501/5000). In particular this excludes the limiting profile p=4999/10000,tau=9/20, and every profile in the stated interval with tau>=11/25. The profile passes the bare high-class triangle-free and total degree budgets; no claim it passes all historical optimized conditions. It is a scalar certificate, not a graph realization.

## Scope and verification

No universal forbidden-order theorem. The low-leave class may be absent, and small tau is not ruled out even at high mean. General graph extraction and asymptotic proof are mathematical, not an end-to-end Lean proof. LowLeaveCapture.lean gives the finite centered-column and tail lemmas, capture algebra, complement identity and strict rational thresholds; only claim kernel success after the actual checker receipt. The exact audit includes genuine graphs, including finite rank equality on odd-prime polarity examples, and separate rational profile checks. Novelty relative to the explicitly cited worker baselines, not a literature priority claim.
