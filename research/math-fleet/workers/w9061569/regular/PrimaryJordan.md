# Even-regular leaves: a characteristic-two primary-block obstruction

Research note, independent verification scope for Erdos552.erdos_552.parts.ii.
The canonical H2 asks for a missing order in each sufficiently high even-degree band. This note excludes a family of *prescribed leaves*, not all graphs at any order. W103's regular-factor reduction and rounded cuts are the baseline; G16's finite-field nonsquare eigenspace conditions are not re-proved here.

## 1. A square-root obstruction

Let A be a symmetric integer matrix with even diagonal and even row sums; reduce it modulo 2. Write B=A^2, and let P(T)=T^2+T+1 over F_2. Define u_j=dim ker P(B)^j over F_2. Then the following triple is impossible:

    u_1 = 4 mod 8, u_2 = 2 u_1, u_3 = u_2.

Proof. Extend scalars to F_4 and let w be a root of P. Its two roots w and w^2 are conjugate. The dimensions of the kernels for the two roots coincide, and their direct sum is the kernel of P(B)^j (by coprimality). Hence t=dim ker(B-wI)=u_1/2 is 2 mod 4. Equality of the second and third kernels implies stabilization of the kernels of B-wI. Its primary space V=ker(B-wI)^2 has dimension 2t; the nilpotent restriction of B-wI has only Jordan blocks of length two (there are t blocks, and the dimension is 2t).

The ordinary bilinear form <x,y>=x^T y on the full space is nondegenerate, and B is selfadjoint. The primary space V is nondegenerate: its orthogonal complement is the image of (B-wI)^2, which is disjoint from V by stabilization. The matrix A preserves V since it commutes with B. The primary eigenvalue w is nonzero, so V is contained in the image of B; and A1=0 implies B1=0, so V is contained in the sum-zero space. In characteristic two, <x,x>=(sum x_i)^2=0 on V. The even diagonal of A implies <x,Ax>=0 for every x.

Choose mu in F_4 with mu^2=w and set D=A|_V-mu I. It is selfadjoint, and <x,Dx>=0 on V. Since D^2=B|_V-wI, D^4=0 and rank D^2=t=dim V/2. Every Jordan block of D has length at most four. Its contribution to rank D^2 is max(0,j-2) for length j, at most j/2, with equality only at j=4. Consequently every block has length four and rank D^3=dim V/4=t/2, an odd integer. But the bilinear form (x,y) -> <x,D^3 y> is alternating: <x,D^3x>=<Dx,D(Dx)>=0. An alternating bilinear form has even rank (split off nondegenerate two-dimensional planes inductively). By nondegeneracy of the ordinary form on V, this rank equals rank D^3, contradiction.

In particular, let L be a proposed zero-codegree leave of a k-regular loopless C4-free graph on N vertices, k even. Its degree must be ell=N-1-k(k-1), and B=(k-1)I+J-L. Over F_2, B=I+J+L. For N odd and ell even, split off the constant vector and its sum-zero complement. On constants B=0 and L=0, and on the complement B=I+L. Because P(I+L)=P(L), the nullities of P(B)^j equal those of P(L)^j. Thus the forbidden triple is computable from the proposed leave alone.

## 2. Infinite separating families in every exact H2 degree band

Fix c>=0 and select an odd b in {c+1,c+2}. Put d=b(b+1), a fixed even integer. Choose a prime p>d+1 for which ord_p(2) is odd. For existence, take an odd prime h>d+1 and a prime divisor p of 2^h-1; its multiplicative order is h and p>=h+1.

Choose a sufficiently large fixed square s=p^(2a), with a positive integer a. Construct a d-regular graph Y of order s as a disjoint union of:

* the Cartesian product C_10 square K_(d-1), of order 10(d-1);
* alpha copies of a d-regular Cayley graph on Z/pZ with steps +/-1,...,+/-d/2;
* beta copies of K_(d+1).

The nonnegative alpha,beta exist for large s because gcd(p,d+1)=1: choose beta between 0 and p-1 to match the residue of s-10(d-1) modulo p, then take the nonnegative quotient alpha. Let X be the complement of Y. X is regular of degree r_X=s-1-d, even.

Over F_4 (or its algebraic closure), Y has only length-two Jordan blocks at w and w^2, with exactly 2(d-1) at each root of P. To see this, write the C_10 adjacency as T+T^{-1}, where T is the cyclic shift. Its polynomial T^10-1 is (T^5-1)^2 in characteristic two; each fifth root gives a single length-two block. The two inverse pairs of nontrivial fifth roots give w and w^2 respectively under z -> z+z^{-1}; the linear coefficient 1+z^{-2} is nonzero, preserving the block length. The odd clique K_(d-1) has adjacency J+I, diagonalizable with eigenvalues 0 and 1, multiplicities 1 and d-2. In the Cartesian sum this either preserves or swaps the two P roots, giving 2(d-1) blocks per root. The Cayley filler diagonalizes over F_(2^h), which does not contain F_4 because h is odd; the clique filler has only eigenvalues 0 and 1. Thus neither filler contributes. All these primary spaces are sum-zero because Y has even row sums and the eigenvalues are nonzero.

For t>=a let q=p^t, M=q^2, N=sM=(p^(a+t))^2 and k=p^(a+t)-b, even. Then N=(k+b)^2 belongs to the exact H2 band (k+c+1)^2 <= N < (k+c+3)^2. Let ell=N-1-k(k-1). Since k=-b modulo s, ell=r_X modulo s. The integer r=(ell-r_X)/s is even, positive for sufficiently large t and O(q).

There exists a simple r-regular Cayley graph H on the additive group F_p^(2t) with every nonprincipal real eigenvalue of absolute value o(q). Here is a direct existence proof. Select r/2 independent uniform unordered nonzero inverse pairs from the (M-1)/2 pairs. For each nontrivial complex additive character its eigenvalue is a sum of r/2 independent numbers 2 Re chi(v) in [-2,2], with mean -r/(M-1). Hoeffding's inequality and a union bound over M-1 characters show that the probability of a deviation greater than q^(3/4) tends to zero (the exponent is Omega(q^(1/2))). The probability of no repeated pairs is bounded below by a positive constant for fixed c,s because r^2/M is bounded, by the elementary product formula. Therefore for large t one can choose distinct pairs and simultaneously satisfy the spectral bound. This is an existence argument, not a materialized graph at those huge orders.

Take the lexicographic product L=H[X], adjacency H tensor J_s + I_M tensor X. Its degree is sr+r_X=ell. On the real fiber-zero-sum space the eigenvalues of X are -1 minus eigenvalues of Y, hence at most d-1. On the fiber-constant space orthogonal to global constants the eigenvalues are s times nonprincipal eigenvalues of H plus r_X, hence o(k). Thus the largest nonprincipal eigenvalue of L is o(k). The prescribed Gram B=(k-1)I+J-L has eigenvalue k^2 on constants and all other eigenvalues k-1-lambda(L)>0 for large t. In particular it is positive definite and has diagonal k and off-diagonal entries 0 or 1.

Over F_2 the decomposition into fiber constants and fiber sum-zero vectors is direct because s is odd. On the latter, B=I+X=Y (J terms vanish). On fiber constants B=I+J_M+H since s odd and r_X even. The odd abelian group characters diagonalize H over F_(2^h), and J_M also diagonalizes in this basis. Thus the constant-fiber restriction has no P primary space. The sum-zero restriction has M copies of Y's P-primary blocks. Therefore

    u_1 = 4(d-1)M, u_2=8(d-1)M, u_3=u_2.

Both d-1 and M are odd. This is exactly the forbidden triple, so B has no symmetric integer square root with even diagonal and even row sums. In particular it has no loopless k-regular adjacency square root.

## 3. Separation from ordinary rounded cuts

For a subset S of size z and mean k z/N, W103's ordinary squared-norm cut condition demands

    1_S^T B 1_S >= N mean^2 + R(1-R/N),

where R=(k z) mod N. For z<=N/k the rounded lower bound is simply k z, and follows from the nonnegative off-diagonal entries and diagonal k. For z>=N-N/k apply the same reasoning to the complement (the centered variance and rounding correction are unchanged). In the middle, the centered spectral lower bound is (k-1-lambda_max_nonprincipal(L)) z(1-z/N). For all sufficiently large k this exceeds N/4 because z(1-z/N)>= (N/k)(1-1/k) and lambda_max_nonprincipal(L)=o(k). The rounding correction is at most N/4. Thus every ordinary indicator-cut inequality holds.

Moreover gcd(k,N)=1, since p>b. No proper nonempty subset has integral mean. The integral-mean joint parity constraints from previous research are vacuous. For the unconstrained two-side parity envelope, when 0<R<N and 0<z<N the possible numbers of ceil-valued coordinates in S form the integer interval [max(0,R-(N-z)),min(R,z)], which contains at least two consecutive integers. One can make the internal sum even without increasing ordinary rounding energy. Thus the previous scalar parity-envelope tests also hold. No assertion is made that these matrices satisfy a square determinant, all signed-vector tests, or all other historical obstructions.

## 4. Finite audits and scope

The accompanying audit uses exact bitset Gaussian elimination over F_2; positive definiteness of the small prescribed candidates is certified by exact Bareiss leading principal minors (floating eigenvalues only prefilter random candidates). It tests actual C4-free even-regular controls including C20, C60, C100 with nonzero pure P-primary parts: nullities (8,16,16), which meet the necessary divisibility. A finite positive-definite candidate at N=121,k=10,ell=30 has nullities (4,8,8); its random search seed and full edges are in the JSON. The finite candidate is in the c=0 canonical H2 band, but is not asserted to pass all cuts. The infinite families, by contrast, provably pass all ordinary indicator and individual parity-envelope cuts for sufficiently large t, for each fixed c. The fiber primary-block calculations are replayed for b=1,3,5,7. No root or universal missing-order theorem follows from this family exclusion. The mathematical proof uses elementary Jordan and alternating-form theory plus Hoeffding; it is not yet fully Lean-formalized.
