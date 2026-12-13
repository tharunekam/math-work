# Regular exact-pronic rank-two obstruction from the exact quartic diagonal

## Scope

Let h tend to infinity, d=h(h+1), N=d²+d/2+eta with eta in {0,1}, and G be a simple d-regular C4-free graph. Fix a=2 or 3. Count by r all nonprincipal adjacency eigenvalues with multiplicity outside {h,-h-1,h+a,-h+a-1}. If d/2+eta is divisible by 8, then r>=3 for sufficiently large h. More precisely, for a=2 divisibility by 4 suffices; for a=3 and d/2+eta congruent to 1 modulo 8, r>=4 eventually. For each eta there are infinitely many h with d/2+eta divisible by 8 (h=0 mod 16 for eta=0, h=5 mod 16 for eta=1). Combined with the preceding fixed-trace reductions, this excludes regular exact-pronic fixed-nonnegative-trace bulk-pair spectra with r<=2 on these progressions. It does not exclude arbitrary regular spectra, irregular rank two, or prove the Ramsey root.

## Exact quartic residue

Write A for adjacency, J for the all-ones matrix, Q=J+dI-A², s=N+d-d², and T=tr(A³). The diagonal of Q is 1, all entries are binary, and its row sum is s. On the nonprincipal subspace Q has eigenvalues g=d-x², satisfying -s<=g<=d. (For sufficiently large d the principal eigenvalue d is simple: otherwise Q on a second d-eigenvector would have eigenvalue d-d² of absolute value greater than s.)

Define
    P(x)=(x²+x-d)(x²-(2a-1)x+a(a-1)-d).
Its four roots are exactly the four distinguished eigenvalues. Put
    R=P(A)-P(d)J/N.
The matrix R is supported spectrally only on the exceptional eigenspaces. For bounded r, every exceptional |x|=O(sqrt(d)), and
    P(x)=g²+O(d^(3/2))
uniformly (a fixed). Thus R differs from the positive semidefinite sum of g² times the exceptional orthogonal projections by a symmetric matrix of trace norm O(r*d^(3/2))=o(N). In particular sum of negative parts of the diagonal entries of R is o(N). This last qualification is essential: R need not itself be positive semidefinite.

Let q_i=(A³)_ii be the even triangle-edge degree. Since (A²)_ii=d and (A⁴)_ii=2d²-d by codegree uniqueness, polynomial expansion gives
    R_ii=d²-2ad-2(a-1)q_i-P(d)/N.
Exact polynomial division gives
    P(d)/N=d²-(2a+1/2)d+a²-eta+1/4+epsilon,
    epsilon=[d(-a²/2+2a*eta+eta-1/8)-a²*eta+eta²-eta/4]/N=O(1/d).
Hence
    R_ii=d/2+eta-a²-1/4-2(a-1)q_i-epsilon.
The unperturbed entries lie in a single residue class modulo 4(a-1). If L is the unique positive representative of this class in (0,4(a-1)), negative entries are separated from zero by a fixed positive amount, for large d. The negative-part budget therefore implies only o(N) entries are negative. All other entries are at least L-epsilon, and the negative total is o(N). Thus
    liminf tr(R)/N >= L
on any fixed residue subsequence. On the other hand, for bounded r
    tr(R)/N=sum_exceptional (g/d)²+o(1),
where each normalized g is in [-3/2-o(1),1]. Consequently limsup tr(R)/N <=9r/4.

For a=3 and d/2+eta=0 mod 8, L=27/4>9/2, immediately excluding r<=2. For a=3 and d/2+eta=1 mod 8, L=31/4>27/4, excluding r<=3. The previous rank-two quarter-lattice control with squared norms 3/4,11/4,3/4 is also incompatible with the extra regular diagonal residue, regardless of progression, if it is proposed as the limiting exceptional coordinate law: the negative-part error and the mean absolute diagonal error of the PSD spectral replacement tend to zero, so all limiting squared norms must lie in the same closed residue class.

## Cubic trace eliminates a=2 on the remaining progression

For a=2, d/2+eta=0 mod 4 gives L=15/4, so r<=2 forces r=2 (zero padding permitted). Pass to a subsequence on which the two exceptional g/d converge to x,y in [-3/2,1]. Then x²+y²>=15/4. Each square is at most 9/4, so each square is at least 3/2; since x,y<=1 both x,y<-1. Thus x³+y³<=-(x²+y²)<=-15/4.

The exact remainder identity at a=2 is
    (d-X²)^3=(d-X²-2X-5)P(X)+H(X),
    H(X)=7d²-10d-10X³+(-7d-1)X²+(4d+10)X.
Here tr H(A)=-11Nd-10T and H(d)=-17d³+10d². Because Q commutes with A and J, and P annihilates the distinguished roots, the exact spectral identity is
    tr Q³=s³-11Nd-10T+17d³-10d²+
              sum_exceptional [g³-H(x_e)],
where x_e denotes the actual exceptional adjacency eigenvalue. Each H(x_e)=O(d²), so its normalized contribution to tr Q³/d³ vanishes for bounded r. The trace of the exact quartic diagonal, together with tr R=O(N), yields 2T/N=d/2+O(1); therefore T/d³ tends to 1/4. It follows that
    lim tr Q³/d³ = 55/8+x³+y³ <=25/8.
But Q=I+L0 with L0 the nonnegative leave adjacency matrix, and tr L0³>=0, tr L0²=N(s-1), tr L0=0. Therefore
    tr Q³ >= N(3s-2),
whose normalized limit is 9/2. Contradiction.

The new conclusion is a regular-graph obstruction, not a claim about irregular graphs where subtracting the uniform J projector from P(A) would be invalid. The graph proof uses a fixed bound on r; the asymptotic theorem is not end-to-end formalized. The accompanying Lean source checks polynomial identities, residue and limiting scalar contradictions. No explicit degree threshold or external novelty claim.
