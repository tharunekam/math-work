# Hollow Fourier rigidity and sparse collision budget (W9061569 G23)

Scope: actual regular C4-free adjacency matrices and graph-shaped prescribed Gram candidates. Current G23 owner at registry revision 6277, checkpoint e731dee51aa1434650b8836d2488be2d52551bfb. The previous socle-mark result is already committed and is not claimed anew. Preserve W103's rounded-cut attribution. No universal Ramsey forbidden-order claim.

## 1. Individual diagonal equations force translation invariance

Let n be odd and let P be a symmetric circulant n by n matrix over a field F of characteristic not dividing 2n (the argument also works in characteristic 2 if n is odd). Work in a splitting extension containing a primitive n-th root zeta. Write F0[x,i]=zeta^(xi), for x,i in Z/n; its inverse has entries n^(-1) zeta^(-iy). Thus P=F0 diag(lambda_i) F0^(-1) with lambda_i=lambda_-i. Let A be a hollow symmetric square root of P. Commutation follows from P=A^2, so C=F0^(-1) A F0 obeys (lambda_i-lambda_j) C[i,j]=0. Symmetry of A gives C[i,j]=C[-j,-i] (the Fourier Gram pairs i with -i). The individual diagonal identities, rather than merely trace A=0, give

    0 = n A[x,x] = sum_(i,j) C[i,j] zeta^((i-j)x).

Independence of characters (invertibility of F0) yields for every d in Z/n

    sum_(i-j=d) C[i,j]=0.

Suppose the only equal spectral values are inverse pairs: lambda_i=lambda_j implies j=i or j=-i. For any nonzero d, the only potentially nonzero coefficient in this sum is C[i,-i] where 2i=d. Oddness of n makes it unique, so it is zero. Therefore C is diagonal, and A is circulant. This is a hollow-root rigidity theorem over the base field, not a statement about unrestricted symmetric roots: the circulant conclusion descends because it is exactly commutation with translation.

For a real adjacency matrix, this has an immediate consequence. If A is a simple undirected circulant graph of odd order and has degree >=4, its symmetric nonzero generator set contains two generators a,b with a != +/-b. The four distinct vertices 0,a,a+b,b form a C4. Consequently an actual regular C4-free graph of degree >=4 cannot have a symmetric circulant adjacency square with inverse-pair-separated spectrum. Degree two cycles (other than the forbidden C4) are positive controls.

## 2. Quantitative relaxation: few collision frequencies are also impossible

Let E={i : exists j not in {i,-i}, lambda_i=lambda_j}, m=|E|. It is inverse invariant. For C as above, a nonzero offdiagonal C[i,j] with i in E has j in E; otherwise j=-i. For every i outside E with C[i,-i] nonzero, the hollow diagonal equation at d=2i requires another nonzero coefficient, necessarily from E x E (there is only one inverse pair at that difference). Thus both endpoints of every nonzero offdiagonal coefficient lie in

    H = E union {d/2 : d in E-E, d != 0},

where halving is modulo n. In particular |H| <= m + m(m-1)=m^2. This holds even if the constant eigenvalue collides.

Now over C, take a real binary adjacency root A, maximum row degree Delta, and the cyclic shift S. The difference M=A-S A S^(-1) has its Fourier matrix supported on H x H, since diagonal Fourier coefficients cancel. Consequently each physical-coordinate row of M has Fourier support contained in -H (depending on Fourier sign convention), of cardinality at most m^2. It has physical support of cardinality at most 2 Delta. The elementary finite Fourier uncertainty inequality for a nonzero vector u is |supp u|*|supp F0^(-1)u| >= n: use the unitary-normalized transform, bound each Fourier coefficient by sqrt(|supp u|/n)||u|| using Cauchy-Schwarz, and sum squared magnitudes on its Fourier support. Hence if 2 Delta m^2<n then every row of M is zero and A is circulant.

In particular for a hypothetical k-regular C4-free graph of odd order n and k>=4 with circulant Gram P, necessarily

    2 k m^2 >= n.

At Ramsey scale n~k^2 this forces m >= sqrt(n/(2k))~sqrt(k/2). The bound is on the count of exceptional frequencies, not the number of distinct repeated eigenvalues, and is applicable to actual graph roots. The exact pair-separated theorem is its zero-collision extreme. The proof of Fourier uncertainty is over the complex numbers; the audit of the Fourier support identities over split finite fields is not a claim of the same uncertainty bound over finite fields.

## 3. Prime-order prescribed leaves in every fixed Ramsey band

Let n be an odd prime, L a symmetric circulant leave with nonzero generator set D=-D in Z/n, and P=(k-1)I+J-L. Let G=(Z/n)^*/{+/-1} act regularly on the unordered opposite pairs. Suppose the multiplier stabilizer of D is exactly +/-1. At nonprincipal frequencies a,b, equality of P eigenvalues implies sum_(d in D) zeta^(ad)=sum_(d in D) zeta^(bd). The coefficient difference of the degree <=n-1 polynomial has constant coefficient zero; by irreducibility of Phi_n=1+X+...+X^(n-1) over Q it must be zero (any multiple has all coefficients equal, so constant zero forces all zero). Hence aD=bD and b=+/-a. The principal eigenvalue k^2 is distinct for large k in the construction below; also regularity A1=k1 would preserve its constant line regardless. Thus the preceding theorem excludes every actual adjacency realization for k>=4. Connectivity of the leave holds for every nonempty D because n is prime.

Fix any nonnegative integer c. For each sufficiently large prime n, take the largest even k with (k+c+1)^2<=n; then n<(k+c+3)^2. The required leave degree r=n-1-k(k-1) is even, and b=r/2=Theta_c(k). Let M=(n-1)/2, and choose uniformly b of the M opposite pairs. The probability that the selected subset has a nontrivial stabilizer tends to zero: for each prime divisor ell of M, invariance by its subgroup requires ell|b and gives probability binom(M/ell,b/ell)/binom(M,b). Using binom(M,b)>=(M/b)^b and binom(M/ell,b/ell)<=(eM/b)^(b/ell), this is <=(e b/M)^(b/2) for sufficiently large n (ell>=2). The union over at most log_2 M prime divisors tends to zero.

At a fixed nonprincipal ordinary Fourier frequency the sampled sum of 2cos is the corresponding L eigenvalue. Its expectation is -b/M because the full sum over opposite pairs is -1. Reveal selections without replacement; the conditional expected-final-sum increments have absolute value at most 4 (conditional change is the revealed value minus the current mean multiplied by (R-s)/(R-1), with R remaining pool elements and s remaining draws including the current one; R=1 deterministic). Azuma-Hoeffding and a union bound give failure probability <=2n exp(-k^2/(128b)) for deviation k/2 at some frequency. This tends to zero. Thus for every sufficiently large prime n there exists a choice with trivial stabilizer and all nonprincipal L eigenvalues in absolute value <=2k/3-1. The principal P eigenvalue is k^2 and all centered P eigenvalues >=k/3, in particular P positive definite. Its determinant is an integer square: inverse-frequency pairs account for all nonprincipal eigenvalues, and the product over one value per pair is Galois invariant and integral.

All signed integer rounded-norm conditions hold by the exact spectral sufficient condition previously proved in circulant_rank_gap.md (preserve W103's rounded-cut attribution): n>=k^2, 3n(k+3)<=4k^3 for large k, and centered spectrum >=k/3. In addition, the prescribed P admits a hollow symmetric marked square root over F2. In the cyclic group algebra squaring in characteristic two doubles exponents; as n is odd, this is a permutation. Define the root coefficient at a to be the P coefficient at 2a. It is symmetric, has zero diagonal since k even, and has row sum k^2=k=0 mod2. Thus these prescribed leaves at infinitely many actual H2-band orders pass real PSD, square determinant, all signed rounded norms and the hollow marked F2-root test, yet fail actual binary adjacency realizability. No integer Gram factor or passage of every other necessary test is asserted for this asymptotic random family.

## 4. Strict finite-field diagonal separation with exact integer Gram factors

Take (n,k,T)=(53,6,{0,2,29,33,45,48}) or (79,6,{0,2,16,28,39,49}). Each T is a cyclic Sidon set: its 30 ordered nonzero differences are distinct. Define R[x,y]=1_T(y-x); P=R^T R=RR^T. Then P has diagonal k, binary offdiagonal, row sum k^2 and a square binary Gram factor R with matching row/column degrees. Over Q, R is invertible: nonprincipal eigenvalues f(zeta^a), f(X)=sum_(t in T) X^t, are nonzero by prime-order cyclotomic irreducibility (f is not a constant multiple of Phi_n); its principal eigenvalue is k. So P positive definite with square integer determinant. All signed integer norm-and-sum conditions hold by R (no numerical spectrum needed). The orders are in the exact H2 band for c=0, and n=79 also for c=1.

Let Q[x,y]=1 when x=-y, otherwise zero. Q is an involution, QRQ=R^T. A0=RQ is symmetric, A0^2=RR^T=P and A0 1=k1. Each of its diagonal entries is 1_T(-2x); its integer trace is k, hence trace zero over F3. This explicit root passes the complete simultaneous symmetric-root, degree-mark and trace-zero requirements in F3, not merely the earlier interval tests. It is not hollow. We prove that every hollow symmetric root in F3 is impossible, even allowing arbitrary F3 entries.

For both n, 3 has multiplicative order n-1 modulo n, so Phi_n is irreducible over F3. The nonprincipal eigenvalue is lambda=f(zeta) f(zeta^-1). The 30 differences have multiplier stabilizer exactly +/-1, as independently enumerated; their zero-one coefficient differences retain this property in F3. The prime cyclotomic polynomial argument thus gives exactly (n-1)/2 distinct inverse-paired nonprincipal values. They are nonzero since f(zeta) is nonzero. The principal eigenvalue k^2=0 is separate. The exact hollow rigidity theorem forces any proposed hollow symmetric F3 root to be circulant.

Write q=3^((n-1)/2), so zeta^-1=zeta^q. If the root is circulant with symmetric coefficients in F3, its eigenvalue r at zeta is invariant under zeta->zeta^-1, hence belongs to F_q. But exact polynomial exponentiation modulo Phi_n over F3 gives

    lambda^((q-1)/2) = -1

for each candidate. A nonzero square in F_q has this power 1, so lambda has no square root in F_q. This is a contradiction. Equivalently f(zeta)^((q^2-1)/2)=-1, and lambda is the norm from F_(q^2). The modular checks are exact quotient-field calculations, not numerical approximations. The binary F2 square root described in section 3 also works on both finite candidates.

These are strict finite-field separations: a degree-marked symmetric trace-zero F3 square root exists, but no hollow symmetric F3 square root exists. The finite integer Gram factors are connected as incidence matrices (their difference sets generate the prime cyclic group); the prescribed leaves are connected as well. This does not claim that the finite candidates pass all other primes, all previous graph-specific incidence obstructions, or that arbitrarily large degree strict finite-field separation has been obtained. The scalable result in section 3 is a separate real/characteristic-two necessary-condition separation, not a scalable version of section 4.

## 5. Verification and limits

The exact independent executable audit uses integer Bareiss determinants, F3 polynomial arithmetic in the cyclotomic quotient, direct matrix multiplication of both Gram factors and reflection roots, explicit F2 hollow roots, 510 small odd cyclic Cayley graphs (44 C4-free, 36 nonempty), and 320 synthetic split-field hollow commuting matrices (201 inverse-pair-separated, 119 collision controls, 3012 nonzero Fourier collision support tests and 201 diagonal perturbations). It reproduces its output byte-for-byte. The two finite cases have det R respectively 40013337973132506 and 521280677774321492636118, and exact norm Euler residue 2 in F3. The accompanying seven Lean auxiliary declarations cover local algebraic identities and the scalar collision budget; the complete Fourier, random-selection and graph arguments are mathematical. The strict Lean run must succeed before recording kernel acceptance. No comprehensive external novelty or canonical root proof is asserted. This is research on one family of prescribed leaves, not nonexistence of all graphs at any unbounded sequence of orders.
