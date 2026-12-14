# Variable-radix carry smoothing from conditional moments
Research only. Distinct continuation of the active owner's VARIABLE-RADIX.md at b0cd4db6f66513bab1e26ba800a3d32b9261513d. The exact root remains open. This resolves the nonstationary carry heat-kernel extension under a uniform compactness and noncollinearity hypothesis, not the unrestricted balanced problem.

## 1. Exact conditional moment identities
Let O be the Eisenstein lattice, g_j have pairwise coprime split norms Q_j, P=product Q_j, and T_j be common complete representatives modulo g_j and its conjugate. Assume T_j lies in a disk of radius C sqrt(Q_j), and is not collinear. Use the variable-radix weights and exact carry kernel from the pinned VARIABLE-RADIX.md:
    w_j=product_{i<j}g_i product_{i>j}bar(g_i),
    e_j=a_j-b_j-c_j+d_j=bar(g_j)c_{j-1}-g_j c_j,
    M_j(x,y)=Q_j Pr(e_j=bar(g_j)x-g_j y).
Here the digit c_j in the expression a_j-b_j-c_j+d_j is separate from the carry; below denote the four digits by a,b,d,f and their signed sum by e=a-b-d+f.

For any r mod g_j, given e=r in the quotient, every three of the four digits remain independent and uniform on T_j. Indeed for any three choices the missing residue is uniquely specified, and the complete transversal supplies exactly one fourth digit. There are Q_j^3 equally probable tuples for each residue. This holds for the conjugate quotient as well. Hence every polynomial in the four real two-dimensional digits of total degree at most three has exactly its unconditional mean when conditioned on e=r: each monomial uses at most three distinct digits. In particular
    E[e | r]=0,
    E[e e^T | r]=4 Cov(T_j),
    E[e^{tensor 3} | r]=0.
The last identity also follows from the unconditioned symmetry swapping positive and negative digits. These are conditional identities, not merely unconditional variance estimates.

Let rho_j=bar(g_j)/g_j, R_j=rho_1...rho_j, and X_j=R_j^{-1}c_j for the carry chain started at zero. Given the past, the distribution of e is that of four uniform digits conditioned on e=bar(g_j)c_{j-1} mod g_j; thus X_j-X_{j-1}=-R_j^{-1}e/g_j is a bounded increment, mean zero, deterministic covariance Sigma_j, and zero conditional third tensor. The norm of the increment is <=4C even if the containing disk is not centered at zero, since the signed sum cancels its center.

The eigenvalues of Sigma_j are bounded above and below by positive constants depending only on C. For the lower bound, in any unit direction at least Q_j/2 points lie within sqrt(2 Var) of the projection mean (Chebyshev). Disjoint disks of radius 1/3 around these points fit in a rectangle of width 2 sqrt(2 Var)+2/3 and length 2C sqrt(Q_j)+2/3. Area comparison implies Var>=c(C) Q_j for sufficiently large Q_j. For bounded Q_j, translate one point to zero; there are finitely many lattice subsets in the bounded disk, and every noncollinear set has positive definite covariance. Taking a finite minimum handles these exceptions. The deterministic rotations and scaling by 1/sqrt(Q_j) preserve these bounds. Collinear small seeds are explicitly excluded.

## 2. Self-contained uniform small-ball lemma
Suppose a planar adapted process X_k has increments H_k with |H_k|<=B, zero conditional mean and third tensor, and deterministic conditional covariance satisfying lambda I<=Sigma_k<=Lambda I. There is a fixed L>=1 and A depending only on B,lambda,Lambda such that, uniformly in the initial point, the time-inhomogeneous sequence, and center y,
    Pr(|X_n-y|<=L) <= A L^2/(L^2+n).
No independence of increments or lattice alignment is required.

Proof. Fix n,y; let G_k be independent centered Gaussians with covariance Sigma_k, independent of the process. Set
    f_k(x)=E exp(-|x+G_{k+1}+...+G_n-y|^2/(2L^2)).
Then f_{k-1}(x)=E f_k(x+G_k). With s=L^2+n-k, the covariance matrix of this Gaussian convolution is comparable to s I. The explicit Gaussian formula yields
    f_0(x)<=C_0 L^2/(L^2+n),
    |D^4 f_k(x)| <= C_1 L^2/s^3 exp(-c_1 |x-y|^2/s).
Here and below constants are uniform for L>=1, and tensor norm is any fixed Euclidean norm. Indeed differentiation gives degree-four-or-less polynomials in the scaled coordinates times a Gaussian, and polynomial factors can be absorbed by halving its exponent.

Taylor expand through degree three at X_{k-1}. The conditional moments of H_k and G_k agree through degree three. For the fourth-order integral remainder, use |x+theta h-y|^2 >= |x-y|^2/2-|h|^2. For H_k use boundedness; for G_k use the uniformly bounded expectation of |G_k|^4 exp(c_1 |G_k|^2/s) once L is chosen larger than a constant depending on Lambda. Consequently the absolute conditional comparison error is at most
    C_2 L^2/s^3 exp(-c_2 |X_{k-1}-y|^2/s).
Telescope E f_n(X_n)-f_0(X_0) using the Gaussian recursion. The first floor(n/2) errors sum to at most C_3 L^2/(L^2+n)^2 by the pointwise bound.

For the late errors let B_m be the supremum of the probability of any disk of radius L at time m over all admissible processes with deterministic start. Partition the plane into squares of side L, each contained in a radius-L disk. The sum over squares of the supremum of exp(-c_2 |x-y|^2/s) is <=C_4 s/L^2 for s>=L^2: bound the squares in successive distance-L annuli (O(j+1) at annulus j) and sum the Gaussian tail. Therefore the expected late error at k is at most C_5 B_{k-1}/s^2.

On the terminal disk, f_n>=exp(-1/2). Assume by induction B_m<=A L^2/(L^2+m) for m<n. For n>=4 and k>floor(n/2), L^2+k-1 >= (L^2+n)/3, so the sum of the late errors is <= 3C_5 A L^2/(L^2+n) times sum_{t>=0}(L^2+t)^(-2). The latter sum is <=2/L^2. Choose fixed L large enough that exp(1/2)*6 C_5/L^2<=1/2. The early error and initial term together are <=C_6 L^2/(L^2+n), after multiplying by exp(1/2). Choose A>=2C_6 and A>=4, which also handles n<=3 by B_n<=1. This closes the induction. The proof works on arbitrary planar supports and does not require a nearest-neighbor minorization.

## 3. Actual energy and actual distance obstruction
By the exact telescoping carry representation, E(W)=P^3 (M_1...M_b)(0,0), counting actual equal physical differences of the full P-point ambient set W. The lemma bounds the return probability by C'/b (with constants depending only on compactness C). Thus E(W)<=C' P^3/b for arbitrary nonstationary prime-block sizes and rotations satisfying the above hypotheses.

Let disjoint opposite masks have sizes a,c, density product delta=ac/P^2. For two independent full ambient words the j-th physical difference is centered, independent across j, and has modulus <=2C sqrt(P). Coordinate Hoeffding gives Pr(N(diff)>X)<=4 exp(-X/(C'' b P)). Take X=C'' b P log(8/delta); at least ac/2 actual mixed pairs have squared norm <=X. Cauchy and the actual additive energy imply their attained nonzero vector set Z has size >= c_0 delta^2 b P.

As in CARRY-HEAT-KERNEL.md, the number of pairs of nonzero Eisenstein lattice vectors of equal squared norm <=X is O(X log(2X)): remove a gcd, after which the coprime factors are conjugates up to one of six units; count the possible common gcd by a disk bound and sum inverse norms. A second Cauchy inequality over the actual vector labels therefore gives
    K >= c_1 delta^4 b P / (log(8/delta) log(2X)).
Since delta>=P^(-2), Q_j>=7, and b<=log(P)/log(7), log(2X)=O_C(log(2P)).
    K >= c_2 delta^4 b P / (log(8/delta) log(2P)).
For balanced n=eta P at fixed positive eta this excludes K=o(n/sqrt(log n)) whenever log P=O(b^2). More generally the sufficient obstruction is eta^7 b/(sqrt(log P) log(8/eta^2)) bounded below. This closes a variable-radix regime (not just fixed Q=7); it does NOT exclude highly separated large blocks with b=o(sqrt(log P)), arbitrary collinear local seeds, or arbitrary vanishing density. Nor does it settle an accuracy-dependent H without controlling eta. The bound concerns actual mixed edges; no claim that a necessary residue condition is a realized palette.

Review: same-worker mathematical derivation, no external or kernel proof of the analytic lemma. The key checks are the conditional three-digit independence, uniform covariance lower bound (including finite exceptions), Gaussian remainder with unbounded comparison increments, and the scale-L square covering needed to make the induction coefficient small. A point-mass bootstrap directly on the unsmoothed lattice would not justify that small coefficient. Prior exact carry and equal-norm energy lemmas are used with their hypotheses, not claimed anew. No root acceptance or publication.
