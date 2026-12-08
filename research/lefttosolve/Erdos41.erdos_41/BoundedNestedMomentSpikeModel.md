# Nested critical spikes with exact unit-circle moments (research only)

This is an all-rank probability-space barrier, not an integer B3 construction or a resolution of Erdos41.erdos_41. There exists one sequence of unit-circle random variables Y_k whose joint monomials of total degree at most six have exactly the moments of independent uniform phases. In particular all finite weighted balanced B3 moment identities, including repeated-index corrections, hold. Yet at every dyadic N there is a common event of probability comparable to N^-3 with a coherent contribution of constant size to every coordinate in [1,N]. For any fixed bounded number of unit l2 test vectors supported in that prefix with |sum f_k| >= c sqrt(N), their linear forms simultaneously have size >= c' sqrt(N) on a conditional proportion 1-O_c(1/N) of that event. This includes earlier comparable rank windows and positive-density marks. It retains all-direction exact moment identities and microscopic modulus one but not the integer character identities or full continuous major-arc profile.

## Rare radial atoms

For M>=4 put x=2-2/(M-2), q=(2-x)/(M(M-x)), p=(1-qM)/x. A squared radius R taking values M,x,0 with probabilities q,p,1-p-q has ER=1, ER^2=2, ER^3=6. All probabilities are nonnegative: 1<=x<2, qM<1, p+q=(M-2+x)/(Mx)<=1. Also 2/M^3<=q<=8/M^3. Attach an independent uniform phase to sqrt(R). The resulting complex variable matches all standard circular Gaussian moments through total degree six.

Use M_j=max(4,2^j) for j>=0 and corresponding q_j,p_j,x_j. Sum q_j <1 since first three contribute 1/4 and remaining sum is at most 1/56. Construct a countable random set S of size at most three by putting, for every finite T of size <=3,

P(S=T)=q_T sum_{U disjoint T, |U|<=3-|T|} (-1)^|U| q_U,

where q_T=product_{i in T} q_i. Absolute convergence follows from summability. Nonnegativity for |T|=2 follows from sum q<1, for |T|=1 by adding nonnegative pair terms, and for the empty set by sum triple products <=sum pair products (each triple counted three times by extending a pair). For every |T|<=3, summing over supersets and grouping the added elements gives P(T subset S)=q_T by binomial cancellation. The empty T gives normalization. Thus the membership indicators are three-wise independent. Conditional on S, choose R_j=M_j if j in S; otherwise independently choose x_j or 0 with probabilities p_j/(1-q_j) and its complement. Attach independent uniform phases to get Z_j. Their joint moments through total degree six agree with independent complex Gaussians: unbalanced phases vanish, while balanced monomials involve at most three independent radials. At most three of the Z_j have the large radius.

## Bounded coherent linear process

In H=l2(N) put v_j=1_[1,2^j]/sqrt(2^j). Dyadic blocks B_0={1}, B_i=(2^{i-1},2^i] for i>=1 have sizes m_i. Put u_i=1_B_i/sqrt(m_i), U=closed span of u_i. S_op=sum_j v_j tensor v_j acts on U and vanishes on U-perp. Its entries on the u_i basis are 2^{1-max(i,k)} sqrt(m_i m_k) <=2*2^{-|i-k|/2}. Row sums <12 bound both l2 and l-infinity operator norms. Let epsilon=1/8. T=(I-epsilon^2 S_op|_U)^(1/2) is given by the absolutely convergent binomial series on l-infinity, with row l1 norm <=1/(1-12/64)<2 (each absolute binomial coefficient <=1).

Take independent families eta_k and zeta_i distributed as the circular M=4 variable above, independent of all Z. Define for k in B_i

X_k=eta_k - (1/m_i)sum_{h in B_i} eta_h
    + (1/sqrt(m_i))sum_l T_il zeta_l
    + epsilon sum_{j:2^j>=k} Z_j/sqrt(2^j).

The first pair of terms is bounded by 4, the middle by 4, the last by epsilon(6+sqrt(2)/(1-1/sqrt(2)))<2: at most three large radii contribute <=2 each, and the remaining terms are a geometric series. Hence |X_k|<=10 simultaneously. The three families contribute covariance I-P_U, P_U-epsilon^2 S_op and epsilon^2 S_op respectively; total covariance I, pseudocovariance zero. Joint moments of all linear combinations through degree six are exactly Gaussian by the matching moments of the underlying families. Infinite series cause no problem: every finite tail linear form in each family has L6 norm 6^(1/6) times the l2 coefficient norm, so converges in L6, and Holder passes mixed moments. The Bessel bound and residual bounded operators ensure the required l2 summability.

On E_j={j in S}, N=2^j>=4, the j contribution to sum f_k X_k for f supported in [1,N] is epsilon times the common unit phase times sum f_k. The remaining terms have conditional second moment <=1 when ||f||_2=1: other radii retain their marginal distributions by pairwise independence conditional on E_j, and distinct phase terms remain orthogonal. The independent residual terms are unaffected.

## Exact unit-modulus upgrade

Set C=20. Given the entire X sequence choose independent Y_k on the unit circle with Poisson-kernel parameter w_k=X_k/C. Since |w_k|<=1/2 this is a probability distribution with density (1-|w_k|^2)/|e^{it}-w_k|^2 relative to uniform phase. Its positive m-th moment is w_k^m, negative moment its conjugate, by geometric series.

For any monomial of total degree <=6 cancel opposite powers at each coordinate using |Y_k|=1. If none remain, the value is one. Otherwise conditional independence and the Poisson moment formula reduce its expectation to C^{-d} times a nonempty monomial in X with at most one sign per coordinate and d<=6. Exact Gaussian joint moments make it zero. Thus Y has the exact joint Steinhaus moment law through degree six. All balanced moments agree with a true integer B3 row by Fourier orthogonality and the B3 uniqueness of multisets. This includes finite repeated-site corrections, without any diffuse-weight restriction.

For unit f supported in [1,N], the conditional mean of sum f_k Y_k given X is sum f_k X_k/C; its conditional centered second moment is <=1 by independence. On E_j remove the coherent term (epsilon/C) times the common phase times sum f_k. The remaining conditional second moment is <=1+C^{-2}, using fresh randomness in phase sampling so the cross term vanishes. If |sum f_k|>=c sqrt(N), Markov gives conditional failure probability <=4(1+C^{-2})C^2/(epsilon^2 c^2 N) for amplitude >=epsilon c sqrt(N)/(2C). A union bound gives the simultaneous assertion. Since 2/N^3<=P(E_j)<=8/N^3, each such linear form has a nonvanishing sixth-moment mass escaping to infinite amplitude along dyadic ranks. The coherent support is the entire prefix, not independent disjoint finite donors.

## Scope

This constructs actual unit-modulus variables with exact finite balanced weighted moments and a nested critical spike law on one probability space. It is not a system of characters of the integer circle; the exact native difference spectrum, integer arithmetic, and full continuous major arc shape are missing. It rules out a contradiction relying only on the stated relaxed constraints. Written proof, not pinned Lean. Exact rational finite regression of the radial and three-wise subset laws and the monomial reduction is in verify_bounded_nested_moment_spikes.py. No original solution or upstream submission.
