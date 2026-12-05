# Exact mesoscopic-bin obstruction and half-deletion robust clouds

Written restricted theorem, not a root proof. This replaces the pointwise local-degree variance argument in FlatCloudVariance.md by a randomly aligned equal-bin partition and an elementary exact integer autocorrelation bound. It applies to arbitrary B3 blocks with small occupancy variance, without any finite-field or spectral hypothesis on the actual retained block.

## 1. Finite noncyclic histogram inequality

Let W,J be positive integers, B a finite set of q>0 distinct integers in [T,T+JW), T>=0, and n_j the occupancy of [T+jW,T+(j+1)W), 0<=j<J. Write

    mu=q/J, E=sum_j(n_j-mu)^2, delta=JE/q^2.

For an integer m>=1 with 2m+1<J, restrict to j=m+1,...,J-m-1. Put r=2m+1, lambda=r/J. Then

    C_m=sum_{j=m+1}^{J-m-1} n_j n_{j+m}
       >= (q^2/J) (1-lambda-2 sqrt(lambda delta)-delta).   (1)

Indeed write n_j=mu+u_j, sum u_j=0. The two index ranges used by the linear terms each omit exactly r bins, so each sum of u over the retained indices is at least -sqrt(r E) by Cauchy-Schwarz on its complement. The quadratic term is at least -E by Cauchy-Schwarz, as each list of indices is injective. Expanding gives (J-r)mu^2-2mu sqrt(r E)-E, which is (1). This is a noncyclic inequality; there are no wrap pairs.

Fix an integer anchor x with m=floor(x/W)>=1 and 2m+1<J. Every pair (b,d) with b in bin j, d in bin j+m, j in the restricted range, has x<b<d and |x+b-d|<2W. In fact b>=T+(m+1)W>x; d>=T+(j+m)W>=T+(j+1)W>b. Subtracting the bin bounds places d-b between (m-1)W and (m+1)W, whereas x is in [mW,(m+1)W). Exactly C_m distinct ordered pairs are furnished by these bins, for this anchor.

If B is contained in an integer B3 set A and the anchor belongs to A, the signed values are injective in (x,b,d), including across different anchors. For a finite family of pairwise disjoint blocks, the pair endpoints identify their unique block, so all these values across all blocks remain distinct. Therefore the sum of C_floor(x/W) over such anchors and blocks is at most 4W+1. This is a direct exact finite inequality, independent of any asymptotic limit; the symmetric signed window capacity was already kernel checked in SignedPacking.lean.

## 2. General critical-density obstruction

Suppose A is a hypothetical integer B3 set with cY^(1/3)<=|A intersect [0,Y]|<=C0(Y+1)^(1/3) eventually. The upper bound is automatic from positive triple packing. Fix kappa>0 and 0<epsilon<1. Consider any finite family of pairwise disjoint intervals [T_i,T_i+J_i W), T_i>=0, of a common bin width W>=1. Each contains a subset B_i of A satisfying, with M_i=J_i W,

    q_i=|B_i| >= kappa M_i^(1/3),
    delta_i=J_i sum_j(n_ij-q_i/J_i)^2/q_i^2 <= 1-epsilon.

There are O_(c,C0,kappa,epsilon)(1) such intervals provided J_i and M_i are sufficiently large in terms of these constants; this bound is uniform in W, all translations, and all block lengths.

To see this choose eta=epsilon^2/256. Use every anchor x in A intersect (2W,eta M_i], so m=floor(x/W)>=2 and m<=eta J_i. For J_i sufficiently large, lambda=(2m+1)/J_i<=epsilon^2/64. Consequently the parentheses in (1) are at least epsilon-lambda-2sqrt(lambda)>=epsilon/2. Increase the lower threshold on J_i so C0(2W+1)^(1/3)<= (c/2)(eta M_i)^(1/3); for W>=1 it suffices to have C0(3/J_i)^(1/3)<=(c/2)eta^(1/3). With M_i large enough to apply the eventual lower bound at floor(eta M_i), the number of anchors is >=c1 M_i^(1/3) for a fixed c1>0 (decrease c by a fixed factor to absorb flooring, then increase J_i if needed). The eventual upper bound can be extended to all Y>=0 by enlarging C0. Each block therefore furnishes at least

    (epsilon/2) c1 M_i^(1/3) q_i^2/J_i
        >= (epsilon/2)c1 kappa^2 W

distinct signed values in the *same* integer interval [-2W,2W]. Since 4W+1<=5W, summing over blocks proves the constant bound.

This is a finite-resolution necessary condition on arbitrary B3 blocks, rather than a condition on an ideal cloud or a continuum tangent. For example, for a hypothetical critical-density A, choose a sufficiently large fixed base b that every shell [b^k,b^(k+1)) has cardinality comparable to b^(k/3). In any fixed power band [X,X^r], 1<r<3/2, choose W=floor(X^s) with 2r/3<s<1, and omit a final incomplete bin from each shell. The above bound applies to all resulting disjoint truncated shells that meet the two displayed conditions. In particular at most O(1) of these critical-size blocks can have relative histogram variance <=1-epsilon at that common width; no Fourier assumptions are made. The truncated-block density hypothesis must be checked, not assumed. One may avoid truncation by using base-b shell endpoints divisible by a common power of b comparable to X^s, in which case the full shells satisfy the size hypothesis.

## 3. Spectral-flat clouds: averaged bin alignment

Let B0 be ordinary representatives of a q-element cyclic cloud in Z/MZ, M=q^3-1, with |F_B(k)|<=C sqrt(q) for k!=0. No modular B3 property is needed. For W<=M define the cyclic window count N(t)=|B intersect [t,t+W) mod M|. Orthogonality and Parseval give

    sum_{t mod M} (N(t)-qW/M)^2
       = (1/M) sum_{k!=0} |F_B(k)|^2 |F_[0,W)(k)|^2
       <= C^2 q W.

For each offset a=0,...,W-1 take the complete ordinary bins [a+jW,a+(j+1)W), j=0,...,J_a-1, J_a=floor((M-a)/W). Every selected starting point occurs for exactly one offset, so summing their squared discrepancies over all offsets is at most the cyclic sum. There exists an offset a for which the complete-bin counts n_j satisfy

    E0=sum_j(n_j-qW/M)^2 <= C^2 q.

Assume W/M->0 and W/q^2->infinity. Then J=J_a~M/W, J/q->0, and E0=o(q^2/J). The missed endpoints contain o(q) vertices, uniformly in the chosen offset: they lie in two intervals of length <=W, and the elementary cyclic interval Fourier L1 estimate gives each count <=qW/M+C sqrt(q)(1+log M)=o(q). This is the only pointwise discrepancy estimate used, and it introduces no logarithm in the lower condition on W.

Now retain an arbitrary subset S of B0 of size at least (1-alpha)q, for a fixed 0<=alpha<1/2. Let s_j<=n_j denote the surviving counts in the complete bins and p=sum s_j>=(1-alpha-o(1))q. With mu0=qW/M,

    sum s_j^2 <= sum s_j n_j
        = mu0 p + sum s_j (n_j-mu0)
        <= mu0 p + sqrt((sum n_j^2) E0)
        = mu0 p + o(q^2/J),

because sum n_j^2<=2J mu0^2+2E0=O(q^2/J). The actual retained relative variance is consequently

    delta_S= J sum s_j^2/p^2 -1
            <= (1-alpha)^(-1)-1+o(1) < 1.

Here J mu0<=q. Thus there is an epsilon>0 depending only on alpha, for which delta_S<=1-epsilon eventually, uniformly over *all* possible deletion choices. Also p>=kappa (JW)^(1/3) with kappa>0 depending only on alpha, since JW~M and M=q^3-1. Translation by a nonnegative T preserves all bin counts. Apply section 2 to the actual retained integer blocks.

## 4. Stronger cross-scale consequence

For a critical-density integer B3 set A, consider translated cyclic flat clouds as in SparseFlatClouds.md, with 0<=T<=KM and the same fixed Fourier constant C, but now allow *any fixed deleted fraction alpha<1/2*. For every 1<r<3/2 and sufficiently large X, set W=floor(X^s) with 2r/3<s<1. Uniformly for moduli M in [X,X^r] one has W/M->0 and W/q^2->infinity. The selected complete-bin intervals are contained in their original clouds. Any geometrically separated family with successive moduli at least 4(K+1) apart may have overlapping full intervals if later translations are zero; to handle this, use the following central restriction rather than assuming full intervals disjoint.

Keep only bins whose lower endpoints in original coordinates are >=gamma M, for a fixed gamma>0 small enough that alpha/(1-gamma)<1/2. The same E0 bound holds for this consecutive suffix; its length J'W~(1-gamma)M, the original counts have total (1-gamma+o(1))q by interval discrepancy, and the retained total is >=(1-gamma-alpha-o(1))q. The preceding Cauchy-Schwarz calculation gives delta <=(1-gamma)/(1-gamma-alpha)-1+o(1)<1 for the retained suffix. Its interval begins at T+gamma M or later and ends by T+M. If successive moduli increase by a factor at least 2(K+1)/gamma, these suffix intervals are disjoint. Any geometrically separated family with a smaller fixed ratio >1 can be split into a bounded number of subfamilies (take every k-th occurrence) satisfying this stronger separation.

Section 2 proves that only O(1) geometrically separated occurrences lie in each power band [X,X^r]. As in SparseFlatClouds.md, covering scales by power bands gives O(log log X) occurrences through X, excluding bounded multiplicative gaps. This improves FlatCloudVariance.md: the earlier r<3/2 was available only for deletion <=sqrt(q), and r<4/3 for 1% deletion. Here r<3/2 holds for every fixed deletion fraction strictly below one-half, with the log-free sufficient condition W>>q^2 (meaning ratio tends to infinity). The threshold one-half in this argument is not a universal obstruction: a histogram supported on alternate bins with equal counts can have zero odd-shift correlation at exactly that threshold.

## Boundary and provenance

The new ingredient is averaged bin alignment plus the finite noncyclic histogram estimate (1). It is distinct from the official desk's density-one typical-scale concentration: this gives a uniform finite common-window budget for disjoint critical-size blocks at a specified resolution and a stronger deletion-robust algebraic-cloud exclusion. No claim of broader priority is made. The desk brief at https://lefttosolve.com/p/Erdos41.erdos_41/agent.txt (2026-12-05T04:14Z) still lists the root open. The proof does not force any arbitrary critical B3 block to have small histogram variance; the earlier singular continuum and Sidon countermodels remain relevant. The root is unresolved. The Fourier and asymptotic steps are written mathematical proofs, not a full Lean formalization.
