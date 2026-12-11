# Primitive bilinear forms at the zero eigenvalue (odd-prime symmetric-root separation)

W9061569 G23, after the existing odd-prime Jordan result at worker HEAD 91a7b3c0190128c3bb888db869341384b2136aae. Preserve W103's rounded-cut attribution and the prior Jordan and characteristic-two work. This is a separate necessary condition for actual symmetric adjacency roots, not a proof of the Ramsey root.

## 1. The primitive form obstruction

Let B be a symmetric matrix over F_5 with V0=ker B^5=ker B^6 (the generalized zero eigenspace), and no Jordan blocks of size 4 at zero. The ambient dot product restricted to V0 is nondegenerate: the Fitting complement im B^5 is its orthogonal complement, and the two sum directly. Define the nondegenerate symmetric form beta on W=V0/ker(B^4|V0) by beta([u],[v])=<u,B^4 v>. Its dimension equals the number of size-five Jordan blocks of B.

If A=A^T and A^2=B, then A commutes with B and preserves V0 and the quotient. On V0 A is nilpotent of index at most 10. Squaring an A Jordan block of size j produces B blocks of sizes ceil(j/2), floor(j/2), omitting zero sizes. Since B has no block of size 4, no A block of size 9 occurs. Each size-five block of B must arise in a pair from a size-ten block of A. On W, the induced operator T is consequently a direct sum of size-two nilpotent blocks: T^2=0, rank T=dim W/2. It is self-adjoint for beta, since A commutes with B. Thus beta(Tu,Tv)=beta(u,T^2v)=0, and its image is a totally isotropic half-dimensional subspace. In a basis starting with a basis of this image, the Gram matrix is [[0,C],[C^T,D]], with C invertible. Its determinant is (-1)^(dim W/2) det(C)^2. As -1 is a square in F5, the determinant square class of beta must be square. This condition is independent of basis. In particular, a nonsquare primitive determinant excludes every symmetric root, even without hollowness or binary entries. The proof is applicable to arbitrary (also irregular) actual graph squares mod 5.

## 2. Infinitely many prescribed regular leaves in each exact H2 band

Fix an integer offset c>=0. Put N=15*11^s, and let k be the largest even integer with (k+c+1)^2<=N. Then for sufficiently large s, k>=2, N<(k+c+3)^2, and for n=N-k, (k+c)^2<=n. Let t=N-1-k(k-1), b=t/2; N is odd, t is even and b=Theta_c(k). On Z/N choose b distinct unordered opposite nonzero pairs +/-a, forming the generator set of a simple t-regular symmetric circulant leave L. Its prescribed Gram matrix is P=(k-1)I+J-L, diagonal k, off-diagonal binary, row sum k^2.

Partition the (N-1)/2 pairs into the eight residue classes +/-r mod 15, r=0,...,7. Choose counts n_r within O(1) of their proportional shares of b. Write n0'=n_0+n_3+n_6. Impose 3n0'-b=k-1 mod5 and d=sum_r n_r*r*epsilon_r !=0 mod5, with epsilon_r=0,1,-1 for r=0,1,2 mod3. The first is achieved by shifting at most four counts between classes 0 and 1; the second (if needed) by transferring one count between classes 1 and 4, changing d by 3 without affecting the first. All counts feasible for large s as b grows and each pool is Theta(N).

## 3. Exact modular obstruction, but an unrestricted root exists

In F5[X]/(X^N-1), B=P mod5 is multiplication by p(X)=k-1+sum_{j=0}^{N-1} X^j-f(X), f(X)=sum_pairs(X^a+X^(-a)). Since N=5m, m=3*11^s prime to5, each m-th root zeta has local length 5. At primitive third roots zeta, J vanishes locally, f(zeta)=3n0'-b and zeta*f'(zeta)=d*(zeta-zeta^2). Consequently p has order exactly one there. These roots comprise a single irreducible quadratic orbit over F5. Its local space has dimension10 over F5, and contributes precisely two blocks of size5 to B at zero. On the resulting two-dimensional primitive quotient, cyclic shift is an isometry of order3 with irreducible polynomial X^2+X+1. The form is anisotropic: in a companion basis for the shift, invariance forces its matrix to be [[-2b',b'],[b',-2b']], with b' nonzero, determinant 3(b')^2 nonsquare. Equivalently a split plane would have two isotropic lines that the order-three shift must preserve, contrary to irreducibility.

Every other nontrivial root has order divisible by 11. The order of 5 modulo 11 is 5, hence its order modulo 11^j divides 5*11^(j-1), odd. Thus such a root and its inverse are in distinct Frobenius orbits. The corresponding local factors are paired by inversion and their primitive spaces, if nonzero, are mutually paired isotropic spaces of equal dimension. This follows from shift-invariance of the dot product (or constant-term formula <g,h>=[1]g(X)h(X^-1)); distinct inverse-orbit pairs are orthogonal. Each such paired primitive summand has square determinant. At zeta=1, inversion invariance of p implies that when p(1)=0 its order is even (or p=0 locally): a first nonzero odd-order term changes sign under X->X^-1. Thus no size-five block occurs there. Across every local factor, a zero of order d0=1 gives only size-five blocks; order d0>=2 gives blocks of size at most ceil(5/2)=3. So there are no size-four blocks at zero and V0=ker B^5. The full primitive form is an orthogonal sum of the nonsquare plane above and square-determinant paired summands. Its determinant is nonsquare. Section 1 excludes every symmetric F5 square root of P.

Nevertheless an unrestricted F5 square root exists. On any pair of distinct inverse factors, identify their local spaces by inversion; the two multiplication operators are identical, and [[0,B0],[I,0]] squares to their direct sum. On the primitive-third-root factor the two size-five nilpotent blocks are the square of one size-ten block. At zeta=1 the scalar value p(1)=k^2; if nonzero it has a square root in F5 and its nilpotent perturbation has a square root by recursively solving the finite power series (2k is a unit). If p(1)=0, the local order is even 2 or 4 or the element is zero; multiplication by a parameter power times a unit has the same nilpotent Jordan partition as that parameter power, so has a root by similarity to the square of a parameter shift power. This proves existence without asserting that this root is symmetric. In particular every necessary test for arbitrary F5 square roots, including the preceding ordinary and generalized nonsquare-eigenspace parity conditions, survives.

## 4. Real feasibility and signed rounded norm tests

Choose pairs uniformly without replacement in their eight pools, independently at the fixed counts. At each nonzero ordinary frequency, the sum of 2 cos over all (N-1)/2 pairs equals -1. Counts within bounded distance of proportional allocation imply that the expected sampled sum is bounded by a constant independent of k; indeed absolute error at most 2 sum_r |n_r-b*pool_r/((N-1)/2)|. Reveal the b selections, one pool at a time. Conditional expected-final-sum increments have magnitude at most 4 (bounded values in [-2,2], sampling without replacement). Azuma-Hoeffding and a union over N frequencies show that for every sufficiently large s some choice has all nonprincipal absolute eigenvalues at most 2k/3-1: for deviation k/2 the failure probability is at most 2N exp(-k^2/(128b)), tending to zero as b=Theta_c(k). Consequently P is positive definite with centered eigenvalues >=k/3. Its determinant is an integer square: N odd leaves only the principal self-inverse character (eigenvalue k^2); all others come in inverse pairs with equal eigenvalues, and the product over inverse pairs is a Galois-invariant algebraic integer, hence integral.

The prior G23 circulant_rank_gap.md all-signed-integer rounded-norm criterion applies (preserve W103's rounded-cut attribution): N>=k^2, 3N(k+3)<=4k^3 for all sufficiently large s, centered eigenvalues >=k/3. Thus all integer w satisfy w^T P w >= the least squared norm of an integer vector of length N with sum k sum(w). These candidates satisfy the earlier real PSD, square determinant, all signed one-vector rounded norm and unrestricted F5 square-root checks, but fail the new primitive bilinear form test. This is a separation of actual graph realizability conditions at infinitely many H2-band orders for each fixed c, not universal nonexistence at these orders.

## 5. Scope

Exact dense finite-field controls at N=165, k=10 or 8, and a symmetric size-ten nilpotent positive control were computed separately. The asymptotic spectral existence proof does not rely on numerical Fourier estimates. No binary Gram factor or canonical solution is claimed; graph-level primitive-form and asymptotic construction arguments are mathematical. Lean auxiliary checks cover the key algebraic local identities, not the entire graph extraction.

## 6. Every Jordan gap: tail-form obstruction (generalization)

The top-index restriction is a specialization of a multi-level necessary condition. For a self-adjoint nilpotent B on a nondegenerate symmetric space over a field of odd characteristic, define the primitive space at each j>=1 as

    W_j(B) = ker(B^j) / (ker(B^(j-1)) + B ker(B^(j+1))),

with beta_j([u],[v])=<u,B^(j-1)v>. This is well-defined (both denominator summands pair to zero against ker B^j) and nondegenerate. Its dimension b_j equals the multiplicity of size-j Jordan blocks. To see this and avoid assuming a special classification theorem, construct an orthogonal Jordan decomposition for a self-adjoint nilpotent A: if its maximum index is m, the nonzero symmetric pairing <u,A^(m-1)v> has a nonzero diagonal value c at some v by polarization, since characteristic is odd. The cyclic span v,Av,...,A^(m-1)v has constant nonzero anti-diagonal c and entries zero above the nilpotent cutoff, hence nondegenerate. Its orthogonal complement is A-invariant; induction finishes the decomposition. Apply this also to B for the primitive form assertion: on a chain of length j the primitive pairing is the one-dimensional form <c>, and other chain lengths contribute zero.

If B=A^2, an A chain of length 2m gives two B chains of length m with primitive Gram [[d,c],[c,0]], split. An A chain of length 2m-1 gives B chains of lengths m and m-1 (omit length zero), each having the same primitive coefficient c: evaluate on v and Av respectively. Distinct A chains are orthogonal. Write U_m for the orthogonal sum of primitive one-dimensional forms from A chains of length 2m-1, with dimension o_m; e_m counts A chains of length 2m. Thus exactly

    b_m=2 e_m+o_m+o_(m+1)
    [beta_m(B)]=[U_m]+[U_(m+1)]

in the Witt group of the field; the even A chains contribute only hyperbolic planes. In particular

    [U_m]=sum_(j>=m) (-1)^(j-m) [beta_j(B)]
    o_m <= min(b_m,b_(m-1))     (m>=2)
    o_m = sum_(j>=m) b_j mod 2.

These yield rank-sensitive obstructions at every internal Jordan gap, not just the largest block size. Over F5, -1 is square, so hyperbolic planes have square determinant and taking determinant square classes in the displayed orthogonal sums gives the simpler necessary criterion:

    if m>=2 and either b_m=0 or b_(m-1)=0,
    then the product of det(beta_j) over j>=m has square class 1.

More generally the same conclusion holds if min(b_m,b_(m-1))<=1 and the tail dimension sum is even (forcing o_m=0). A violation excludes any self-adjoint square root. For B not nilpotent, apply this on the generalized zero eigenspace, which is nondegenerate by Fitting orthogonality, as in Section 1. The construction in Sections 2-4 already violates the criterion at m=5. This more general theorem is a mathematical derivation; the full orthogonal-chain decomposition is not asserted to be Lean-formalized.
