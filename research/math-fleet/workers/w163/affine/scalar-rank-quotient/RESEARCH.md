# Quotient-profile repair bypasses low-rank scalar forms without restricting vertices

This strengthens scalar-rank-selection/RESEARCH.md. It is a second analytic theorem on the same isolated W163 research handoff; root open, no live-claim or registry changes.

Let V=F2^m, E=F2^h with nondegenerate alternating pairing, F: exterior^2 V -> E linear, and M_lambda as before. Fix an integer R tending to infinity and define

    L = span{lambda in E : rank(M_lambda)<R}.
    K <= L^perp,  K intersect L = {0},
    k = dim K.

One may take K to be a complement of L intersect L^perp in L^perp, with k=h-dim L-dim(L intersect L^perp). Assume

    100 sqrt(R) <= k <= h <= R/16.

Then for every Q with polar form induced by F, every unrestricted adaptive pair switch, and every X subset V of size >=2^(m-R/64), the triple coloring has an affine-independent monochromatic set of size >=sqrt(R)/20 for all sufficiently large R.

This statement does NOT require a bound on the ranks of scalar forms in L, on their number, or on the cost of simultaneously making them vanish. In particular, even when there is no known large common isotropic subspace for L, it suffices that its symplectic quotient retains >=100 sqrt(R) dimensions. A simpler sufficient condition is h-2 dim L >=100 sqrt(R). This is stronger than the previous rank-distance theorem whenever there are low-rank scalar forms that can be ignored in the quotient.

## 1. Projected profile collision controls the entire exceptional cluster

Let pi:E->K* be the map a -> (lambda -> <a,lambda>). It is surjective by nondegeneracy on E (nondegeneracy on K is not required). It annihilates L because K<=L^perp. For s in V put q_s(x)=pi(F(s wedge x)). Write

    D_s(U)=Pr_{x,y uniform in U}[q_s(x)=q_s(y)].

Use the same even-mask expansion and profile block decomposition as Section 3 of the preceding note, but continue to use the FULL feature profile p_s(x)=F(s wedge x) for the high-rank blocks. For the correction bilinear form T, define

    B_T={lambda in E: rank(M_lambda+T)<R/2}.

If B_T is empty, all blocks are high rank. Otherwise choose lambda0 in B_T. For every lambda in B_T, subadditivity of rank gives rank(M_(lambda+lambda0)) < R, so lambda+lambda0 lies in L. Consequently B_T lies in one affine coset lambda0+L, and pi(B_T)={pi(lambda0)}.

All exceptional profile blocks p_s(x)=a,p_s(y)=b have a+b in B_T. Their combined probability is bounded by

    Pr[q_s(x)+q_s(y)=pi(lambda0)]
      = sum_mu nu(mu) nu(mu+pi(lambda0))
      <= sum_mu nu(mu)^2 = D_s(U),

where nu is the distribution of the PROJECTED profile q_s(x) on U. The last inequality is Cauchy-Schwarz, since translation permutes the possible profile values. There is no factor |L| and no union over low-rank scalar forms. This is the essential improvement over merely allowing many exceptional individual blocks.

All other blocks retain normalized ambient operator norm <=2^(-R/4). Their sum over the original E-valued profiles is bounded by 2^(h-R/4)*2^m/|U|. Thus on |U|>=2^(m-R/32),

    cut_U(even mask) <= D_s(U)+2^(-5R/32).

Every ingredient is deterministic and uniform over the correction T, adaptive switch and reservoir.

## 2. Rank-good selection for the projected joint map

For lambda in K minus zero we have lambda outside L, hence rank M_lambda>=R by definition of L. The map q_s:V->K* is a linear feature profile of dimension k. Its scalar functionals are exactly M_lambda(s,-) for lambda in K (using the natural bidual). Thus the rank-good extension lemma from the preceding note applies with k replacing h; it does not require any symplectic form on the new feature target, only the stated scalar rank bound.

Choose d=floor(R/(4k)), Pmax=floor(sqrt(R)/8), delta=2^(-sqrt(R)). Maintain the direction span of ALL ever-added anchors good for the joint q-map on every subspace of dimension <=d. The bound on excluded extensions is

    2^p + d*2^(m-R+(p+k)d) <=2^(m-R/2)

for p<=Pmax, by the same inequalities as before. This remains negligible relative to the link degree on any eligible reservoir.

When an even-mask direction has D_s(U)>delta, restrict to a largest q_s fiber and delete an anchor from that mask, retaining all historical anchors in the rank-good direction span. The irreversible-deletion argument again gives independent repaired directions. After d repairs, the joint q-map has rank kd>=3R/16, contradicting the maintained reservoir size >=2^(m-R/32). Repair costs <=sqrt(R) bits each. Because k>=100 sqrt(R), total entropy through Pmax additions and d possible repairs, including the initial X restriction, remains

    R/64+Pmax(Pmax-1)/2+3Pmax+d sqrt(R) < R/32

for large R. The all-equal even Fourier expansion and two-color focusing work verbatim, using the projected collision estimate instead of the full profile collision. One group has at least (Pmax-d+1)/2>=sqrt(R)/20 affine-independent vertices. No restriction of V to kill the low scalar subspace occurred.

## 3. Consequences and remaining obstruction

For fixed rho>0, take R=floor(rho*m). A deterministic symplectic feature map with h<=R/16 cannot be a superquadratic Ramsey counterexample if, for this R, the span of scalar forms of rank below R has symplectic quotient dimension >=100 sqrt(R). In particular, a necessary condition for a counterexample in this parameter window is

    dim L + dim(L intersect L^perp) > h-100 sqrt(R).

This is a structural condition on the low-rank spectrum, independent of the pair switch. When L has a low-total-rank basis, the separate pruning corollary still applies even if this quotient is small. The remaining intermediate regime is therefore concentrated in maps whose low-rank scalar spectrum occupies most of the symplectic degrees of freedom and cannot be removed cheaply by a common isotropic restriction.

A further potential direction is to exploit that L is generated by individually low-rank alternating forms, rather than assume its entire span consists of low-rank forms (the latter is false in general). A decomposition into low-rank-generated symplectic pairs or a rank-vs-isotropic-codimension inverse theorem might reduce this near-Lagrangian regime. No such theorem is asserted here. This does not solve Erdős 161(i), and originality is not externally confirmed.

## 4. Verification scope

The quotient collision bound is elementary and is audited with exact integer counts, including low-rank clusters, nontrivial quotient fibers and independent random profile multisets. These are finite checks of the algebraic identities, not a proof of the asymptotic statement. The preceding pinned helper workflow remains separate. No stock checker or publication credit is justified.
