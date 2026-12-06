# Weighted signed-spectrum compression and a uniform spectral obstruction

Written proof, not a kernel certificate. This is a dual, operator-valued strengthening of the signed-triple packing argument. It does not assume Fourier flatness, a common physical binning, or any residue distribution. It gives a new sufficient condition for excluding many late shells at a common scale, not the unrestricted root.

## Exact finite operator inequality

Write e_k(t)=exp(2 pi i k t) on the circle with normalized Haar measure. Let P,F be disjoint finite subsets of an integer B3 set (repetitions allowed), p=|P|>0. Let V_P be the span of the orthonormal characters e_x, x in P. For g in L2 of the circle put

    G_d(x,y) = Fourier(g)(x-y+d), x,y in P;
    H(x,y) = Fourier(|g|^2)(x-y).

In particular G_0 is the compression of multiplication by g to V_P, and H is positive semidefinite. For every finite F, the following is a positive-semidefinite matrix inequality:

    sum_(a,b in F, a != b) G_(a-b)^* G_(a-b) <= H - G_0^* G_0.      (1)

There is no dependence on |F| on the right. For any normalized u in C^P, U=sum_x u_x e_x, Bessel also gives

    sum_(a != b) |Fourier(g |U|^2)(a-b)|^2
       <= u^*(H-G_0^*G_0)u.                                       (2)

Proof: the integers x+a-b for x in P and distinct a,b in F are all distinct, and avoid P. Indeed equality of two such labels is equality of triples x+a+b'=x'+a'+b; since P and F are disjoint the old vertex is the same, then pair uniqueness and a!=b recover the entire ordered record. Equality to an old singleton would imply an equal pair sum with one old and one late term, forcing a=b. Thus the old characters and all the shifted characters indexed by these labels form a single orthonormal system. Apply Bessel to gU, whose coefficients at x+d are (G_d u)_x. Its squared norm is u^* H u. Since this works for every u, (1) follows. Apply Cauchy-Schwarz to u^*G_d u for (2). This also proves (1) for an infinite F interpreted as increasing finite sums of positive semidefinite matrices. The argument is exact in integers, without residue aliasing.

Both (1) and its trace are sharp as general inequalities: g=1 gives equality, and for g=e_(a-b) with distinct a,b in F, one off-diagonal block is the identity while G_0=0. The latter follows from the same signed-label disjointness.

## Mixed-sum compression and eigenvalue bound

The mixed characters e_(x+a), x in P, a in F, are orthonormal by B2. In their basis the compression K of multiplication by g is the block matrix K_(a,b)=G_(a-b). Hence its block-diagonal part is I_F tensor G_0, and (1) yields

    ||K - I_F tensor G_0||_HS^2 <= tr(H-G_0^*G_0).                 (3)

Here HS is the ordinary Hilbert-Schmidt norm, not normalized by the dimension. For real g the matrices are self-adjoint. If lambda_i and mu_i are their respective eigenvalues in decreasing order, the usual Hermitian Hoffman-Wielandt inequality gives sum_i (lambda_i-mu_i)^2 <= the same right side. This standard inequality can also be proved by expanding the squared norm in eigenbases; the squared overlaps of the two orthonormal bases are a doubly stochastic matrix, and the rearrangement inequality bounds the cross trace by the scalar product of the decreasing eigenvalue lists.

For a measurable frequency set E, set g=1_E and e=Haar(E). Then H=G_0, 0<=G_0<=I, and

    tr(G_0-G_0^2) <= p e(1-e),      ||G_0||_op <= min(1,p e).       (4)

Indeed every diagonal entry of G_0 is e, and its squared Hilbert-Schmidt norm is at least p e^2. In particular the number of mixed-sum concentration eigenvalues of K exceeding ||G_0||_op+epsilon is at most tr(G_0-G_0^2)/epsilon^2. This holds for every E, including a disconnected or adaptively selected set, and arbitrary coefficient vectors, not just constant-coefficient exponential sums. For a fixed unit old vector U, (2) has the sharper upper bound lambda(1-lambda), lambda=integral_E |U|^2, by Jensen on G_0.

## Consequence for arbitrary critical shells

Let F_i be any pairwise disjoint late subsets disjoint from P. Define L_i to be the largest possible fraction of L2 mass on E of a polynomial supported on P+F_i, allowing completely arbitrary complex coefficients (not necessarily a product of an old and a late polynomial). The same E must be used for all blocks. Let tau=||G_0||_op. Then

    sum_i (max(0,L_i-tau))^2 <= tr(G_0-G_0^2).                    (5)

For each i the Rayleigh quotient of the repeated diagonal block is at most tau. Thus its positive excess is at most the operator norm, hence at most the Hilbert-Schmidt norm, of the within-F_i off-diagonal block matrix. Sum the squared bounds over i; these matrices use disjoint ordered pairs in (3) for the union F. This proves (5), including countably many blocks by monotone limits. One can similarly bound the sum of squared excesses of all individual concentration eigenvalues, not just the top one, by applying Hoffman-Wielandt separately to each block.

Suppose a hypothetical critical B3 sequence has positive lower cubic density and choose P=A intersect [0,H]. Elementary upper and assumed lower cubic counts give p comparable to H^(1/3). For any common adaptive E with e<=C/H, (4) gives tau=O(H^(-2/3)) and right side O(H^(-2/3)). Consequently for each fixed kappa>0 there are only O_{C,D,kappa}(1) disjoint late blocks F_i whose mixed-sum polynomial space has any normalized polynomial of mass at least kappa H^(-1/3) on E. There is no restriction on the physical diameters of those blocks, their coefficients, the shape of E, or the old coefficient directions chosen by different blocks. In particular a growing family of such blocks on any one moving common frequency set would contradict the exact B3 hypothesis. The usual short-window signed-pair packing is one special case obtained from coherent constant-coefficient polynomials on small arcs; the operator statement also applies to non-product vectors and noninterval spectral sets.

For fixed P and g, (3) over the infinite tail has finite squared Hilbert-Schmidt norm. Thus restriction to vertices beyond a cutoff makes the off-diagonal part tend to zero in Hilbert-Schmidt norm, uniformly over all finite mixed-sum coefficient vectors. For any fixed measurable E, the limiting concentration operator is the repeated old compression, not an arbitrary new block-dependent one. This last assertion does not control moving P,E at critical rates without (4)-(5).

## Scope and validation

The existing DiagonalFreeGapSpectrum.md controls projected nonnegative gap distributions and their Fourier square function on physical-bin groups. Here the same exact signed injectivity is used to bound the entire mixed-sum concentration matrix, including arbitrary complex old and late coefficient directions, all cross-block pairs, arbitrary measurable frequency sets, and its eigenvalue distribution. The new sufficient condition does not assert that unrestricted critical rows actually exhibit the required common spectral concentration. The continuum and Sidon countermodels remain relevant to that missing forcing step. No general lower bound on L_i of the required magnitude has been established. Thus this is a partial structural theorem, not a solution.

Deterministic integer-coefficient Fourier regression: verify_weighted_spectral_compression.js, 36 B3 rows, 6480 test-polynomial configurations, 44404 distinct signed-label checks, 32400 scalar/operator-vector inequalities, 6480 trace inequalities, 2160 sharp cases. Exact integer arithmetic for the tested coefficients; finite tests do not certify all complex coefficients or the analytic eigenvalue argument. No Lean verification claimed.
