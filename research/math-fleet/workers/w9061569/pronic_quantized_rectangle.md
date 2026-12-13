# Quantized rectangle mixing and a covariance obstruction

## Statement and scope

Let d=h(h+1) tend to infinity, N=d²+d/2+eta with eta=0 or 1, and G be simple C4-free with minimum degree at least d. Distinguish four integral nonprincipal adjacency eigenvalues h,-h-1,h+a,-h+a-1 for a=2 or 3. Let r count the remaining nonprincipal eigenvalues, with multiplicity.

For a=2 and d/2+eta=0 mod 4, eventually r>=4 (the previous bound was r>=3). For a=3, the following eventual bounds hold at residues 0 through 7 of d/2+eta modulo 8:

    residue    0   1   2   3   4   5   6   7
    r >=      27  31   3   7  11  15  19  23

These results include irregular graphs. For a=2 at residue 3 mod 4, the same covariance budget gives r>=3.

The argument also applies to regular graphs at every fixed offset j>=0 and a fixed integer shift a>=2 (not just a=2,3). Put N=(d+j)²+floor((d+j)/2)+eta, sigma=2j+3/2, beta=sigma²-(a-1). If beta<0, no sequence with bounded r exists. If beta>0, a residue-dependent positive L defined below gives r>=ceil(L/beta) eventually on that residue class. Since sigma² is a nonintegral quarter-integer, beta is never zero. These are spectral-family obstructions, not unrestricted forbidden-order theorems or a solution to the Ramsey root.

## 1. Limit coordinates and two matrix ledgers

For the nearest-band irregular graphs, we use the established bounded-r Perron and degree-surplus estimates of pronic_irregular_rank_two.md and the spectral clustering identity of pronic_rank_one_lattice.md. All original degrees belong to {d,d+1} for large d. For regular graphs at any fixed j, the corresponding estimates are exact or follow directly from the row sum.

Let Q=J+dI-A², k=2(a-1), s0=(2a-1)d, sigma=2j+3/2 (j=0 in the irregular argument). Q is entrywise binary nonnegative. Put

    S=Q²+k AQ,        C=sigma²+k sigma.

Both Q² and AQ are entrywise nonnegative integral matrices; S is integral, even when not symmetric. For regular graphs Q has row sum N+d-d²=(sigma+o(1))d. For the irregular nearest band alpha=O(d^(-3/2)) by the prior bounded-r argument, and Q has row cap N+d-d². Its principal correction Q*=dI-A²+NE, where E is the Perron projection, satisfies ||Q-Q*||op=o(d) and rank(Q-Q*)<=2. E differs in operator and Frobenius norm by o(1) from J/N. The principal adjacency eigenvalue lambda satisfies lambda/d->1, while every nonprincipal adjacency eigenvalue has magnitude O(sqrt(d)) by min-max applied to A²=J+dI-Q on the mean-zero space. In the regular case Q=Q* and lambda=d for sufficiently large d, as the same min-max bound gives a unique absolute principal mode.

Pass to a fixed-r subsequence. Let mu_j, v_j denote the exceptional eigenvalues and corresponding orthonormal real eigenvectors; set g_j=d-mu_j² and take a further subsequence on which g_j/d->x_j in [-sigma,1]. Define the vertex coordinates X_i=(g_j v_j(i))_{j=1}^r. We have

    ||S-s0 I-C J-(X_i dot X_l)_{i,l}||F=o(N),                 (1)
    ||AQ-sigma d² J/N||op=o(d²).                             (2)

Here are details to include higher offsets: on the four distinguished roots, the scalar polynomial (d-mu²)²+k mu(d-mu²) differs from s0 by O(h) for fixed a (direct substitution). On each exceptional root it differs from g_j² by O(d^(3/2)). Q* commutes with A and has principal eigenvalue (sigma+o(1))d. Thus the principal contribution of Q*²+kAQ* is (C+o(1))d² E, and its nonprincipal errors in (1) have Frobenius norm O(sqrt(N)*h+sqrt(r)*d^(3/2))=o(N). Replacing Q* by Q costs o(d²) in Frobenius norm, using the bounded-rank correction of operator norm o(d) and ||A||,||Q||,||Q*||=O(d). The principal contribution in AQ* is (sigma+o(1))d² E, and its nonprincipal operator norm is O(d^(3/2)), proving (2) also after the rank-two replacement. In particular ||S||F=O(N), from (1) and bounded r.

The empirical probability measures of X_i are tight, with bounded second moments, and after passage to a subsequence converge weakly to a probability nu on R^r. Their first moments tend to zero (in the regular case exactly zero, in the irregular case by the Perron projection bound). Uniform integrability of first moments follows from the bounded second moments, so nu has mean zero. The covariance Sigma=integral xx^T dnu(x) exists. It need not capture all the second-moment mass: for every real vector b, lower semicontinuity gives

    b^T Sigma b <= sum_j x_j² b_j².                         (3)

No eigenvector delocalization or second-moment convergence is assumed.

## 2. The new rectangle quantization step

For every pair x,y in supp(nu), equation (1) and integrality give C+x dot y in Z. Indeed the bounded continuous distance-to-Z function of C+X_i dot X_l tends to zero in expectation over independently uniform indices (the diagonal proportion is negligible), and the same is true in the product weak limit. The support-wide claim follows from continuity and positivity of the measure of open support neighborhoods.

We claim the stronger assertion

    C+x dot y >= k ceil(sigma)  for every x,y in supp(nu).    (4)

Suppose s=C+x dot y is an integer less than k ceil(sigma). Choose bounded open neighborhoods U,V of x,y such that |C+x' dot y'-s|<1/4 for x' in U and y' in V. The vertex classes I={i:X_i in U}, J0={l:X_l in V} each have cardinality Omega(N) by weak convergence. Equation (1), discarding the diagonal and the o(N²) pairs whose Frobenius error is at least 1/4, forces S_il=s on all but o(N²) pairs in the rectangle I x J0 (use integrality). If s<0, entrywise nonnegativity already contradicts this. Otherwise on the good pairs, (AQ)_il <= floor(s/k) <= ceil(sigma)-1 because Q² is nonnegative and both summands are integral.

The bad pairs cannot carry a positive fraction of the AQ mass. Indeed 0<=AQ<=S/k entrywise, so ||AQ||F=O(N). By Cauchy-Schwarz the sum over o(N²) bad pairs is o(N²). Hence the rectangle mean of AQ is at most ceil(sigma)-1+o(1).

But (2), evaluated against the two class indicators, gives that this same mean is sigma+o(1): the operator error divided by sqrt(|I| |J0|) is o(d²)/Omega(N)=o(1), and d²/N->1. Since sigma is half-integral, sigma-(ceil(sigma)-1)=1/2. Contradiction. This proves (4).

Therefore the limiting support satisfies

    beta+x dot y >=0,   beta=C-k ceil(sigma)
                        =sigma²-(a-1).                     (5)

Unlike the earlier quarter-lattice property, (5) uses nonnegative *integer* AQ, the separate nonnegativity of Q², and its actual adjacency-driven macroscopic mixing. Mere nonnegative transport or positivity of an abstract Gram array does not imply it.

## 3. A covariance cap without second-moment convergence

Write K(x,y)=beta+x dot y. Its row integral against nu is beta, because nu has mean zero. Since K is nonnegative on support, beta>=0. For beta>0, symmetry and 2ab<=a²+b² give, for every f in L²(nu),

    integral integral K(x,y) f(x) f(y) dnu(x)dnu(y)
        <= beta integral f(x)² dnu(x).                      (6)

The integrals exist: the same bound with |f(x)f(y)| follows from the row-sum identity and 2|ab|<=a²+b². For f(x)=b dot x, mean zero kills the constant part of K, and the left side is b^T Sigma² b. Thus Sigma²<=beta Sigma as quadratic forms. Every eigenvalue of the PSD covariance is in [0,beta], yielding

    0 <= Sigma <= beta I,   tr Sigma <= r beta.             (7)

Combining (3) and (7) gives the stronger budget tr Sigma <= sum_j min(beta,x_j²). This proof allows second-moment loss to concentrated exceptional eigenvectors. It does not identify Sigma with diag(x_j²).

## 4. Actual diagonal residue and the new nearest-band exclusions

At j=0 and a=2,3 the preceding irregular diagonal-precision result gives a mean absolute error o(1) in

    R_ii=d/2+eta-a²-1/4-k q_i + error_i,

where R=P(A)-P(lambda)E, P(X)=(X²+X-d)(X²-(2a-1)X+a(a-1)-d), and q_i=(A³)_ii is even. R differs from the Gram matrix X X^T by trace norm O(r*d^(3/2))=o(N); hence the mean absolute diagonal difference tends to zero. It follows that every support point has squared norm in the closed lattice (d/2+eta-a²-1/4) + 2k Z on a fixed residue subsequence: apply a bounded continuous distance to this lattice to the norm-squared and use weak convergence. The lattice avoids zero. Denote its least positive representative by L. Every support point has norm squared >=L, so

    L <= tr Sigma <= sum_j min(beta,x_j²) <= r beta.        (8)

For a=3, beta=1/4, L for residues d/2+eta modulo 8 is 27/4,31/4,3/4,7/4,11/4,15/4,19/4,23/4. Thus the eventual lower bounds on r are respectively 27,31,3,7,11,15,19,23. A contrary sequence below any one threshold has bounded integer r, so the fixed-r subsequence argument applies.

For a=2, beta=5/4. Residue zero mod 4 gives L=15/4. Hence r>=3. If r=3, (8) forces each covariance diagonal entry to be 5/4, so by (3) each x_j²>=5/4. Since x_j<=1, all three x_j<-1. But the preceding nonnegative spectral compression theorem (pronic_compressed_trace.md, section 2) gives sum_j x_j>=-3/2; contradiction. Thus r>=4 on this progression, resolving the preceding rank-three survivors. At residue three L=11/4, (8) implies r>=3.

No large graph is constructed. The abstract uniform simplex laws with Gram diagonal r beta and offdiagonal -beta, on r+1 points, show that the covariance cap by itself can be tight. For a=2,r=3 it is the actual adjacency positive cap plus the compressed signed trace that rules out this equality law.

## 5. Higher fixed offsets, regular graphs

For fixed j>=0 set b=2j+1/2, c0=j²+floor(j/2)+eta, so N=d²+b d+c0. For fixed a>=2 and regular degree d, the exact diagonal identity remains

    P(A)_ii=d²-2ad-k q_i.

Polynomial division gives

    P(d)/N = d²-(2a+b)d+H+O(1/d),
    H=a²+2ab-a+b²-c0.

The remainder is linear in d with fixed coefficients (the exact remainder is tested by the audit). Thus R_ii=b d-H-k q_i+O(1/d). Here b d is integral since d is even, and H has fractional part 1/4 because b=2j+1/2. The least positive representative L of b d-H modulo 2k is positive and congruent to 3/4 modulo 1. Pass to a fixed residue class for this lattice, and repeat the same trace-norm diagonal transfer, which holds for bounded r. The result is (8) with beta=(2j+3/2)²-(a-1). If beta<0, (5) and mean zero contradict row nonnegativity even without the diagonal. If beta>0, r>=ceil(L/beta) on the fixed residue class for sufficiently large d. This generalization does not claim to include irregular graphs with degree spread greater than one; then Q need not be nonnegative on the diagonal.

## Verification scope

Mathematical arguments: operator mixing, rectangle quantization, weak limits, covariance inequality and asymptotic graph corollaries. The new Lean module formalizes the finite integer cap, scalar mean gap, general shift identity, finite symmetric nonnegative-kernel quadratic budget, covariance-eigenvalue and rank arithmetic, and final rank-three contradiction. The complete analytic argument is not formalized end-to-end. Exact Python controls use actual small C4-free graphs for integer and rectangle ledgers; simplex controls are abstract Gram laws, not graph realizations. Comprehensive external novelty and an explicit degree threshold are not established. No claim of the full Ramsey root.
