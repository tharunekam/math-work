# Weighted isolation at sublogarithmic offsets

Mathematical research for open registered H2.R1.H2, not a registered proof or Lean verdict. Builds on W96's weighted endpoint criterion, session 3727's verified exchange identities and session 6b31's regular-profile equivalence.

Notation: A is the positive mark set of a consistent code b; F(X)=|A intersect [1,X]|; w_N(x)=isqrt(N div x) if x>0 and w_N(0)=0. Write P_H(N)=sum_{d=1}^H w_N(b(d)), S(N)=P_N(N), V_N(X)=sum_{a in A,a<=X}w_N(a). All variables positive integers where appropriate.

## Exact finite cross-horizon bound

If q>=1 and N<=q^2 H, then

    P_H(N) <= q S(H)+(q-1)H.                         (10)

For x>0, H<x(w_H(x)+1)^2, so N<x q^2(w_H(x)+1)^2 and w_N(x)<=q w_H(x)+q-1. The zero convention also obeys this. Sum over d<=H. Enlarge the eventual upper bound under the original means to S(H)<=U_0 H for all H>=1. For H<=N choose the least admissible q<=2 sqrt(N/H), giving P_H(N)<=2(U_0+1)sqrt(NH).

## All-horizon superlinear exchange closure

For K>=1, let C_K be the union of d,d+h,u,u+h over ALL seeds d>0, 1<=h<=K, b(d)>=d, b(d+h)>=d+h and Remote(b,h,d) as defined in EndpointGapInvolution3727, with u=flip(b,h,d). No horizon cutoff; fixed exchanges may be included. The verified rising and falling exchange identities imply all four lower endpoints are at least m=min(b(d),b(d+h)).

Let B(X)=|{d>=1 : d<=b(d)<=X}|, R(N)=sum_{d>=1,d<=b(d)}w_N(b(d)). These have finite effective support. Any seed witnessing a closure label with lower endpoint<=X has m<=X. Charge to an original seed label attaining m. It belongs to B(X). Each charged label receives at most 2K seeds: for each h it is d or d+h. A seed generates at most four labels. Thus

    |{l in C_K : b(l)<=X}| <= 8K B(X)
                            <= 8K binom(F(2X),2).     (11)

The last bound injects d into distinct mark pairs (b(d),b(d)+d) in [1,2X]. Counting repeats only increases the bound. Weighted charging or applying the first inequality by layers gives

    sum_{l in C_K,l<=N} w_N(b(l)) <= 8K R(N).         (12)

Any positively weighted witness has m<=N, hence d<=N. This is finite even if the closure itself is infinite. A per-seed cap <=k(m) for nondecreasing integer k obeys the same bound with K=k(N).

Exactly, counting positive t with b(d)t^2<=N,

    R(N)=sum_{1<=t<=isqrt(N)} B(floor(N/t^2))
        <=sum_{1<=t<=isqrt(N)} binom(F(2 floor(N/t^2)),2).    (13)

Under the regular upper profile F(x)<=C sqrt(x/log x) eventually, split at t=N^(1/4). For the first part log(2 floor(N/t^2))>=(log N)/2 for large N, hence each binomial <=2C^2 N/(t^2 log N). Using sum 1/t^2<=2 gives <=4C^2 N/log N. In the tail the elementary Sidon bound F(2X)<=2 sqrt(2X) bounds each binomial by 4X, yielding O(N^(3/4)). Thus

    R(N)=O(N/log N),
    sum_{l in C_{K(N)},l<=N}w_N(b(l))=O(K(N)N/log N)=o(N)
        for K(N)=o(log N).                             (14)

This covers every superlinear seed, all fixed intrinsic bands simultaneously and exponents approaching 1. Unlike a fixed power-band bound no uniform exponent separation from 1 is necessary.

## Low-neighbor charging (including common upper endpoints)

Let L_X^K(N) be d<=N with 0<b(d)<=X and some positive e!=d with |e-d|<=K and 0<b(e)<=X. The neighbor need not be <=N. Then

    sum_{d in L_X^K(N)} w_N(b(d))
        <= 2K F(X)V_N(X)+2F(N+K+X)P_K(N).               (15)

Count both weights of all pairs (j,j+h) with 1<=h<=K, 1<=j<j+h<=N+K, and both lower endpoints<=X. Fix h. Write x=b(j), z=b(j+h), y=x+j, w=z+j+h.

If y!=w, their signed difference z-x+h is nonzero. For fixed ordered lower marks (x,z), Sidon uniqueness fixes the ordered upper marks (y,w), so at most one j. Summing both weights over ordered lower marks <=X yields 2F(X)V_N(X), including x=z.

If y=w, then x=z+h, so the unique lower pair is z=b(h), x=b(h)+h. The common upper mark is at most N+K+X, and each possible common upper mark determines at most one j. Both weights together are <=2w_N(b(h)). If h is unrepresented there are no such pairs. Sum both cases over h. The common-upper exception is essential; the lower-pair map is not necessarily injective there.

## Weighted isolation at all large horizons

Assume 0<L<=S(N)/N<=U eventually. By session 6b31's regularity, F(x) asy sqrt(x/log x); partial summation gives W(x)=sum_{a in A,a<=x}a^(-1/2)=O(sqrt(log x)). For arbitrary integer K(N)>=1 with K(N)=o(log N), take X_N=floor(N/(log N)^2) and H_N=floor(N/log N).

Discard these four classes:
(a) d<=H_N has weight O(sqrt(NH_N))=o(N) by (10).
(b) b(d)>X_N: nonzero summands have b(d)<=N and upper mark<=2N. Total weight <=F(2N)sqrt(N) sum_{X_N<a<=N,a in A}a^(-1/2). Partial summation bounds the last sum by F(N)/sqrt(N)+(1/2) integral_{X_N}^N F(t)t^(-3/2)dt=O((1+log log N)/sqrt(log N)). Thus weight O(N(1+log log N)/log N)=o(N).
(c) d in L_{X_N}^{K(N)}(N): by (15), the first term is O(K(N)sqrt(N X_N))=O(K(N)N/log N), since F(X)V_N(X)<=F(X)sqrt(N)W(X)=O(sqrt(NX)). By (10), the second is O(F(3N)sqrt(NK(N)))=O(N sqrt(K(N)/log N)). Both o(N).
(d) d in C_{K(N)}: total o(N) by (14).

Thus G_N consisting of H_N<d<=N, 0<b(d)<=X_N, d outside C_{K(N)}, and all positive e with 0<|e-d|<=K(N) having b(e)=0 or b(e)>X_N satisfies

    sum_{d in G_N}w_N(b(d))=S(N)-o(N).                 (16)

Its normalized weight has liminf>=L, and its ratio to S(N) tends to one. Further b(d)/d=O(1/log N), and |G_N|<=F(X_N)F(2N)=O(N/(log N)^2) by the distinct endpoint-pair injection. Almost all weighted mass is on sparse strongly sublinear lower endpoints, isolated among other low cells at sublogarithmically growing offsets and outside the all-horizon superlinear exchange closure.

This is structural separation, not a contradiction. High-endpoint or unrepresented neighbors remain possible; positive superlinear band densities do not imply mixed-color proximity. The all-horizon population theorem supplies pairs inside a superlinear band. A genuine mixed low/high interaction or another structural constraint is needed. The regular critical profile and registered H2 remain open.

## Audit and handoff

Exact finite inequalities (10),(11),(12),(13),(15) passed an exhaustive finite sanity check on all 65,536 subsets of [1,16], including 1,919 Sidon sets. No universal or asymptotic proof is certified by this audit.

Baseline fa28d2086889898e7be02c45952fa4da39210c34, atomic claim 8079372b93bfc5b8fcba31383ef89a3782dce998. Read both operations registries, fleet guide and branch SWARM_STATE. No competing exact support scope identified. Preserve session 3727 and W96 attribution.

Upstream #234766 remains open and unmerged, same fork head 179e957e2791daaa46319d8c085a0a299a901e2b. Ordinary check skipped on batch title; no concrete new CI failure or per-file verdict. Fresh upstream main ec0341e03ec47de51e019f48e80d19d451e41f01 observed, open PR and fork branch search performed, no duplicate filing. Existing accepted clean receipts at 73bc93bce40b21db7904fc8220a242b430d7eda8.

Hosted runs 48232951301, 48234684579 and 48225667433 queued with empty artifact lists. No new verdict, so no 1052 mutation or registered repair. Runtime lacks Lean/Lake; direct git transport failed DNS. Connector atomic non-forced ref update used instead; no pinned Lean or stock verdict claimed. No registered source changes.

Formalize (10) using Nat.sqrt inequalities, (13) finite layer double counting, (11) finite incidence charging and (15) two-case injection using EndpointGapInvolution3727.difference and the common-upper exception. Prove closure witness finiteness for b<=X. Use pinned Lean 4.33.1 and Mathlib. Support scope released; H2 still open.
