# Generalized-eigenspace parity at an odd prime: scalable separation

W9061569 G23, continuing the regular minimum-degree lane. Preserve W103's rounded-cut attribution, the G16 LeaveParity ordinary-eigenspace theorem, and the G23 characteristic-two circulant separation. This is a new odd-prime higher-kernel obstruction, not a root solution or a claim of external priority.

## 1. Actual regular graph theorem

Let A be adjacency of a simple k-regular C4-free graph of order N, and L its zero-codegree leave. Over any field F, A²=(k-1)I+J-L, and A commutes with L and preserves the centered space H=ker(sum). Fix lambda in F with alpha=k-1-lambda nonsquare. For every j>=1,

    dim_F ker((L-lambda I)^j | H) is even.                 (J)

Indeed K_j is A-invariant, and the restriction Q of L-lambda I to K_j is nilpotent. On this space A²=alpha I-Q, hence det(A|K_j)^2=alpha^dim(K_j). Since alpha is a nonsquare, the dimension is even. Equivalently each Jordan block size for lambda has even multiplicity (take two successive differences of the kernel dimensions). This is stronger than the G16 eigenspace theorem j=1, even if the total primary dimension is also even. It requires neither a semisimplicity assumption nor characteristic zero, and does not assume F's characteristic is prime to N. In fact for any endomorphism satisfying the square-shift identity and commuting with the nilpotent part, the same kernel-power statement holds.

## 2. Scalable prescribed leaves in the exact H2 band

Fix an integer offset c>=0. For positive integers z put k=400z²+2 and let N be the least integer congruent to 180 modulo 200 at least (k+c+1)². Write m=N/4, t=N-1-k(k-1), b=(t-1)/8. Then m is odd, 5 divides m exactly once, t=177 mod 200, b is integral, and t=O_c(k). For sufficiently large z, (k+c+1)²<=N<(k+c+3)². In the R2 H2 parameters n=N-k and d=k, (d+c)²<=n. Thus these are actual minimum-degree test orders, not a fixed-small-leave-degree band.

On the abelian group V4 x Z/m (V4={0,1,2,3} with xor), include the involution (3,0). For each h in V4 choose exactly b distinct unordered nonzero opposite pairs +/-a from Z/m, and include (h,a),(h,-a). All generators are distinct and nonzero; the leave is simple, symmetric and t-regular. For each h let A_h,B_h count the selected opposite pairs with a congruent to +/-1 and +/-2 modulo 5 respectively. Impose

    (A_0,A_1,A_2,A_3) = (3,0,0,2) mod 5,
    (B_0,B_1,B_2,B_3) = (4,4,1,1) mod 5.

There are abundant pairs of each residue class for large k. Choose the counts in each class within O(1) of their proportional share of b, with the residue-0 count absorbing the remaining difference. This is feasible because b=Theta_c(k) and each pool has Theta(m)=Theta(k²) pairs.

Use the four signs chi_0=1, chi_1=(-1)^bit0, chi_2=(-1)^bit1, chi_3=chi_1 chi_2 on V4. The four trivial-frequency eigenvalues of L over C (and their mod-5 evaluations) are t,-1,-1,1 respectively: each h has b pairs and the fixed involution contributes chi(3).

## 3. Odd-prime obstruction invisible to the ordinary eigenspace test

Work over an algebraic closure of F5. Fourier transform the V4 factor (4 is invertible), giving four multiplication operators by f_chi(X) on F5[X]/(X^m-1), where f_chi(X)=chi(3)+sum_h chi(h) sum_{a selected for h}(X^a+X^(-a)). Since m=5m0 and 5 does not divide m0, each root of X^m0-1 has local factor (X-zeta)^5. For zeta=1 set u=X+X^(-1)-2=(X-1)^2/X. In this local ring X^5=1 and

    f_chi(X)-f_chi(1) = (A_chi+4 B_chi) u+B_chi u²,
    A_chi=sum_h chi(h) A_h, B_chi=sum_h chi(h) B_h.

The imposed residues give (A_chi1,B_chi1)=(1,0) and (A_chi2,B_chi2)=(1,1) modulo 5. Consequently at lambda=-1 the local shifts at (chi1,1) and (chi2,1) are u and u², with orders exactly 2 and 4. The dimensions of kernels of their j-th powers are min(2j,5) and min(4j,5). For chi0, f(1)=t=2 mod5; for chi3, f(1)=1. Neither equals lambda.

Every other root zeta is paired with its distinct inverse (m0 is odd). Inversion X->X^(-1) intertwines the two local multiplication operators because f_chi is symmetric, so their kernel dimensions agree. All contributions away from zeta=1 are even in total. Extension of the field does not change rank/nullity. Further, the full generalized lambda=-1 space is centered: sum((L+I)^j w)=(t+1)^j sum(w), and t+1=3 mod5 is a unit. Therefore, with even nonnegative integers q_j,

    dim ker(L+I | H) = 2+4+q_1 (even),
    dim ker((L+I)^2 | H) = 4+5+q_2 (odd),
    dim ker((L+I)^j | H) = 5+5+q_j (even) for j>=3.

Here alpha=k-1-(-1)=k=2 mod5 is a nonsquare. Equation (J) at j=2 rules out any adjacency square root on the centered space, without needing hollowness or symmetry of that root. In particular no actual regular C4-free graph has this leave. The ordinary G16 eigenvalue-dimension condition at this prime survives for every lambda with nonsquare k-1-lambda: only lambda=3,4 in F5 qualify, and the self-inverse blocks contribute either zero or 2+4. Both total primary dimensions are even as well. No claim about all other primes or the stronger characteristic-two test is made.

## 4. Real spectral feasibility and square determinant

Choose pairs independently between the four h and residue pools, uniformly without replacement within each pool, at the fixed counts above. Let K=(m-1)/2, K_i the three pool sizes. Counts n_{h,i} can be chosen with |n_{h,1}-b K_1/K|<=5, |n_{h,2}-b K_2/K|<=5, |n_{h,0}-b K_0/K|<=10. At a nonzero ordinary frequency j mod m, the sum of 2 cos(2 pi j a/m) over all K pairs equals -1. Thus in each h the expected chosen sum is bounded in magnitude by b/K+40, and the absolute value of the full character's expected sum is bounded by 165 for large k including the involution.

Reveal the 4b choices pool by pool. Each martingale increment of the conditional final Fourier sum has magnitude at most 4 (a revealed value minus the pool mean times (R-s)/(R-1) in sampling without replacement). The two-sided bounded-difference inequality gives failure probability at most 2 exp(-k²/(512 b)) for deviation >=k/2. A union over at most N frequencies tends to zero for fixed c. Hence there exists a choice with every nonprincipal absolute eigenvalue <=2k/3-1 for all sufficiently large k. The three nonprincipal self-inverse characters have eigenvalues -1,-1,1, already within the bound.

For P=(k-1)I+J-L the principal eigenvalue is k², all centered eigenvalues are >=k/3, and det P is a square integer. The four self-inverse eigenvalues of P are k²,k,k,k-2=(20z)², whose product is (k²*20z)². Other characters come in inverse pairs with equal eigenvalues. The product taking one eigenvalue from each pair is a rational algebraic integer (Galois permutes the pairs), hence integral. P is positive definite, diagonal k, off-diagonal binary, row sum k².

## 5. Signed rounded cuts

The earlier G23 circulant_rank_gap.md sufficient condition applies verbatim, retaining W103 credit: if N>=k², 3N(k+3)<=4k³, and centered P eigenvalues are >=k/3, then every integer weight w satisfies w^T P w >= the least squared norm of an integer length-N vector with sum k sum(w). For completeness, subtract an integer constant from w to make its mean mu satisfy |mu|<=1/2; both centered energies are unchanged. Put V=sum (w_i-mu)². If V>=3N/(4k), spectral energy >=N/4 already dominates the rounded centered variance. Otherwise with S=|sum w| and M=sum |w_i|, integrality gives S<=2V and M<=V+4V²/N<k by the size condition. If p,n are its positive and negative masses, then binary offdiagonal entries give w^T P w>=k(p+n)-2pn>=k|p-n|, which is the exact rounded target since k|p-n|<k²<=N. Translation back preserves the inequality.

The size hypotheses hold for all sufficiently large k for each fixed c. Thus infinitely many prescribed regular leaves in each fixed H2 band pass PSD, square integer determinant, all signed one-vector rounded norm tests, and the ordinary and total-primary nonsquare dimension tests at F5, but fail the generalized-kernel test at F5. This is a genuine separation of necessary conditions on actual graph realizability, not a statement of universal nonexistence at these orders.

## Scope

No actual Gram factor is constructed. The full Ramsey root and unrestricted minimum-degree witnesses remain open. The probabilistic argument is a mathematical existence proof; finite exact replay and kernel verification are recorded separately. No comprehensive external novelty claim.