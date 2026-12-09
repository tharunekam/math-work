# Canonical mismatch partition with unrestricted erasures (research only)

Let q be an odd squarefree product of split primes with fixed conjugate Gaussian factors. Let A,B be disjoint finite Gaussian masks with all norms divisible by q and all lengths <= sqrt(q) R, R>=1. Let C subset A consist of m>0 points with one common **primitive** orientation word w (no full slot). This is only an anchor submask; the other points of A and all of B may have arbitrary full slots. Denote |B|=n and K the complete squared-distance palette of A x B.

For each b in B define e(b) as the product of primes where b has the opposite nonzero orientation to w. Full slots of b are never counted as opposite. For every a in C and p|q, the difference a-b is divisible by one Gaussian factor of p iff b agrees or is full. If b is opposite and nonfull, neither factor divides a-b, by reduction in the two fields. Therefore gcd(q,N(a-b))=q/e(b) **for every** a in C. Partition B into B_e by this actual e; the actual palettes C x B_e are disjoint. This removes the bounded-erasure assumption from the previous decoding theorem at the cost of requiring a primitive common anchor.

For each e complete the word of b at full slots using w; the completed word v(e) differs from w precisely on e, so B_e lies in gamma_v Z[i] with N(gamma_v)=q. This completion does not duplicate any physical point. Write C=gamma_w U, B_e=gamma_v V_e; |u|,|v|<=R. Removing common factor g leaves alpha,beta coprime of norm e, and the actual normalized differences x=alpha u-beta v. Let l_e=|V_e|. Let r_e,s_e be the numbers of occupied cells of U modulo beta and V_e modulo alpha. The preceding residue-cell proof gives D_e >= m s_e+l_e r_e-r_e s_e actual distinct x, independently of primitive quotients of B_e. For any primitive pin in C, equal labels force v-v' divisible by alpha, hence K_e >= s_e. These arguments also include e=1. Every cell has at most (1+2R/sqrt(e))^2 points, by counting rotated lattice coordinate intervals.

For e>R², K_e >= l_e/9 (and if e>4R², K_e=l_e at that pin, hence K_e>=l_e). Thus with n_hi=sum_{e>R²} l_e we have K>=n_hi/9. More generally the pinned lower bound gives K >= sum_e l_e/(1+2R/sqrt(e))². All these counts are actual labels, not a count of possible CRT residues.

For e<=R², D_e >= m*l_e*e/(9R²); the norm range H<=4eR² and the previously reviewed elementary Gaussian norm second moment bound sum_{h<=H}r2(h)^2<=288H(1+log(sqrt H)) give
  K_e >= m² l_e² e / [186624 R^6 (1+log(2R))].
Here 1+log(2R²)<=2(1+log(2R)). The estimate follows by Cauchy-Schwarz on the attained vectors, not on the entire envelope.

Let L=sum_{e<=R²:l_e>0} 1/e, n_lo=n-n_hi. If n_lo>0, weighted Cauchy-Schwarz yields
  sum e*l_e² >= n_lo²/L,
  K >= m² n_lo² / [186624 R^6 (1+log(2R)) L].
Combining with the high-class bound, for m>=delta R² and n_lo>=n/2,
  K >= delta² n² / [746496 R² (1+log(2R)) L].
If n_lo<n/2, K>=n/18. In particular an actual balanced root witness with a fixed positive-density primitive anchor and n/R² >= c sqrt(log n) L, with log(2R)=O(log n), is impossible. The exact L is only over occupied low classes, not over all assigned words. This is meaningful for highly erased masks where many assigned words share labels; completing relative to the anchor resolves them into disjoint actual classes. With the standard Mertens bound for primes 1 mod 4, L<=prod_{p<=R²,p=1 mod4}(1+1/p)=O(sqrt(log(2R))), so n/R² >= c log n suffices if R is polynomially bounded in n. No prime asymptotic is needed for the exact finite inequality. Note the condition m>=delta R² cannot hold with R superpolynomial in n since m<=n; hence log(2R)=O(log n) is automatic in that density case.

Limitations: the result needs one dense primitive common word; masks without such an anchor are not excluded. It also does not prove a lower bound of the target scale for arbitrary erasure masks or produce a positive construction. The weighted bound is a sufficient obstruction, not an assertion that all labels in the residue classes occur. No historical novelty or root proof claimed.
