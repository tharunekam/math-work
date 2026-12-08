# List-valued repairs: trade actual exceptional mass for entropy deficit

Scoped research handoff from W163 generation 19, immutable base 974f249346f7699f75bb1fa0d2180910ffc35a08. Live registry revision 5175 has an unexpired owner and no related support offer. This is an isolated proposed deliverable, not a competing claim, not a root solution, and not an upstream credit request. No live registry or worker ref changes.

## Main theorem

Use the notation and quadratic triple coloring of projected-rank-clusters/RESEARCH.md:
V=F2^m, E=F2^h symplectic, F: exterior^2 V -> E, M_lambda(s,x)=<lambda,F(s wedge x)>. Fix an integer R tending to infinity, a scalar subspace K of dimension k, and a fixed constant 0<gamma<=1. Let B={lambda: rank M_lambda<R}, ell=max{dim L : L<=K, L subset B}, B_T={lambda: 2 rank(M_lambda+T)<R}, and pi_H(a)=<a,->|H.

Assume 1000 sqrt(R)/gamma <= k <= h <= R/16. For every alternating correction T with B_T nonempty suppose there is H_T<=K such that

    log2 |pi_H_T(B_T)| <= dim H_T - ell - gamma*k.             (1)

There is no requirement that ell<=k/2, dim H_T>=3k/4, or the list size be subexponential or below 2^(k/1000). The projection may depend on T. If B_T is empty the condition is vacuous. Then every quadratic Q of the specified polar form, every adaptive pair switch, and every X subset V with |X|>=2^(m-gamma*R/64) has an affine-independent monochromatic set of size at least sqrt(gamma*R)/20 for sufficiently large R.

In particular a fixed positive gamma and R proportional to m rule out superquadratic diagonal Ramsey growth for these deterministic scalar codes.

## New repair: keep a translated LIST rather than one fiber

For a nonempty even anchor mask let s be its nonzero sum, p_s(x)=F(s wedge x), T the alternating correction from the exact polar expansion in the preceding note, H=H_T, q_s=pi_H p_s and L=pi_H(B_T). The high-rank full-profile blocks have normalized cut <=2^(h-R/4)*2^m/|U| <=2^(-5R/32) on |U|>=2^(m-gamma R/32). The low-rank blocks have absolute cut <= their total mass, which is at most

    e_s(U)=Pr[q_s(x)+q_s(y) in L], x,y independent uniform U.

This is sharper than bounding e_s(U) by |L| times the collision probability. Put delta=2^(-sqrt(R)). If e_s(U)<=delta, the full even-mask cut is <=2delta for large R. If e_s(U)>delta, average over x: some x0 in U satisfies

    |{y in U : q_s(y) in q_s(x0)+L}| > delta |U|.

Restrict to this entire union of fibers and delete one anchor in the mask irreversibly. The entropy cost is at most sqrt(R) bits, **independent of the size of the exceptional list**. The old repair restricted to a single fiber and paid log2|L|+sqrt(R) bits. No assumption of affine structure on L is needed. When B_T is empty no repair is needed.

## Rank accounting for a sequence of list-valued repairs

Maintain exactly the rank-good historical direction span of projected-rank-clusters, with d=floor(R/(4k)). For D of dimension <=d in this span,

    dim J_K(D) >= (k-ell) dim D,
    J_K(D)=span{M_lambda(s,-):lambda in K, s in D}.

The rank-good extension lemma there excludes <=2^p+d*2^(m-R+(p+k)d) candidates when the span has dimension p. Its proof only uses the definition of ell, not ell<=k/2. The earliest deleted anchor argument makes all repaired directions s_i linearly independent, even if each repair uses a different H_i, list L_i and translation v_i. For j<=d the joint map

    P: V -> product H_i*, x -> (pi_H_i p_s_i(x))_i

has rank >=sum dim H_i - ell*j by restriction of the dual joint map. Every remaining vertex satisfies P(x) in product (v_i+L_i). There are <=product |L_i| allowable targets, and each nonempty fiber has size 2^(m-rank P). Therefore, using (1),

    |U| <= 2^(m-rank P) product |L_i|
         <= 2^(m - sum_i(dim H_i-ell-log2|L_i|))
         <= 2^(m-gamma*k*j).                                 (2)

Thus each list restriction still certifies a definite entropy deficit in the ambient space despite paying very little immediate entropy. The old single-fiber proof is a special case of (2). A hypothetical d-th repair contradicts |U|>=2^(m-gamma R/32), since kd>=R/4-k>=3R/16.

## Focusing and noncircular density budget

Take Pmax=floor(sqrt(gamma R)/8). Maintain the prior two color anchor groups, pair-completion invariant with reservoir U, and the rank-good affine-independent historical list. Before each addition, process any even mask whose projected exceptional mass exceeds delta. The direction is nonzero by historical affine independence. After all such repairs, every nonempty even mask has relative cut <=2delta. The exact even-only Fourier formula implies the all-equal link average for t active anchors is at least 2^(1-t)-2delta>=2^-t (t>=1); t=0 is unrestricted. This step remains uniform in the arbitrary pair switch.

For p<=Pmax the excluded extension count is <=2^(m-R/2) for large R: (p+k)d<=R/4+gamma^(3/2)R/32000, and the polynomial prefactor is absorbed. The excluded vertices and diagonal are negligible relative to 2^-t |U| at maintained density. Choose a good new anchor of all-equal link degree >=2^(-t-1)|U|, then retain a common-bit class of at least half those neighbors, excluding the anchor. Add the anchor to that color group. The group invariant and rank-good property follow as before. Cost <=t+3 entropy bits per addition; first anchor freely chosen.

Up to Pmax additions and the first d possible repairs, total entropy loss is at most

    gamma R/64 + Pmax(Pmax-1)/2 + 3Pmax + d sqrt(R)
    <= gamma R/64 + gamma R/128 + O(sqrt(gamma R)) + gamma R/4000
    < gamma R/32.

The inequality uses k>=1000 sqrt(R)/gamma and fixed gamma>0. Hence the density assumption is valid inductively including a hypothetical d-th repair, which (2) excludes. At the end one group has >=(Pmax-d+1)/2 >=sqrt(gamma R)/20 vertices for sufficiently large R. This proves the theorem analytically. No assumption on uniform joint profile ranks, independence of projected lists, or their symplecticity was made.

## Strict threshold separation

For even h tending to infinity let E be any nondegenerate alternating h-space, K=E, V a direct sum of h blocks of dimension 2r, r=floor(sqrt(h)). In a scalar basis e_i, M_e_i is a nondegenerate alternating form on block i alone. Then rank M_lambda=2r wt(lambda). Let R=2r floor(h/16), m=2rh, gamma=1/2. The largest linear subspace in B has dimension ell<=h/16, because an ell-dimensional binary subspace contains a word of weight at least ell by row echelon pivots. For every shifted nonempty B_T, the difference from a fixed member lies in B by rank subadditivity, so |B_T|<=|B|. With H_T=E we have

    log2 |B_T| <= h H2(1/16) <= (3/8)h,
    dim H_T-ell-gamma*h >= (7/16)h.

The entropy bound follows from the binomial theorem and H2(q)<=q log2(1/q)+2q. Thus (1) holds; h<=R/16 and h>=1000 sqrt(R)/gamma eventually. The new theorem applies at R~m/16.

At this SAME threshold the old projected rank-cluster hypothesis fails for every eligible K and H_0: B_0 contains all words of weight <floor(h/16)/2. For any projection pi_H of rank l=dim H, l independent projected coordinate vectors exist, so its image of B_0 contains all sums of any fixed min(l,ceil(floor(h/16)/2)-1) such vectors. Consequently log2 |pi_H(B_0)|>=min(l,ceil(floor(h/16)/2)-1), which exceeds k/1000 for every l>=3k/4, k<=h in the eligible range and sufficiently large h. This is a strict separation of criteria at a fixed rank threshold, NOT a claim the block model evades all prior methods at other thresholds or direct isotropic arguments.

## Next step

Rather than bounding absolute projected list sizes, seek a structural theorem for the **deficit** dim H - ell - log2|pi_H(B_T)|. A fixed-projection sufficient condition follows from B_T+lambda0 subset B. The new method tolerates large projected lists and pays no list-size factor in its greedy entropy budget. The remaining problem is to guarantee a positive linear deficit (or an alternative large monochromatic restriction) for all scalar codes at some linear-in-m rank threshold. No such general dichotomy is proved. The full exact prize root remains open. Standard rank-nullity, preimage counting, and averaging are used, external priority unconfirmed. No official root checker or upstream submission justified. Preserve W99 solved-elsewhere exclusions, W72's previously reconciled canonical landing, and W120's independent ownership.
