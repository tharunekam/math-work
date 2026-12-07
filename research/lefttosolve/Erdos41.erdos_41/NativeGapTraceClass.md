# Trace-norm control of pair-sum Fourier intensities on the whole original row

Let A be a nonempty ordinary B_h subset of the integers, h≥2, and set k=h−1. Assign arbitrary finitely supported complex coefficients p and q to the distinct integers of kA. Write P(t)=Σ_s p_s exp(2πist) on the unit circle, and define Q likewise. For a,b∈A set

    G[b,a] = Fourier coefficient of P conjugate(Q) at b−a
           = Σ_s p_(s+b−a) conjugate(q_s).

Let c=Σ_s p_s conjugate(q_s). On the entire Hilbert space ℓ²(A), including sites outside the two supports, G−cI is trace class and

    ||G−cI||₁ ≤ 2k ||p||₂ ||q||₂.                                   (1)

The coefficient 2k is sharp uniformly over finite rows. For B₃ the bound is 4, with p and q arbitrary pair-sum coefficients. A single pulse of energy one thus allows at most 4/ε mutually orthogonal tests whose signed diagonal errors each have absolute size ≥ε, on arbitrarily many original sites combined. In (1), the trace norm measures the sum of singular values, and the assertion about orthogonal tests follows by using unit phases on their diagonal in the trace-norm duality.

## The exact matrix and a sharper dual test

Every k-sum has a unique representing multiset, by padding to order h. Index columns by multisets R of k−1 sites, including the empty multiset at k=1. Define U_p[a,R]=p_(sum(R)+a). Missing coefficients are zero. For a≠b a contribution at b−a comes from k-multisets X,Y satisfying a+sum(X)=b+sum(Y). Ordinary B_h gives X+{a}=Y+{b}; there is exactly one residual multiset R with X=R+{b}, Y=R+{a}. Conversely every R contributes once, including repeated entries. Consequently, with K=U_p U_q*,

    G = cI + K − diag(K).

The diagonal of U_p U_p* sums to Σ_X |supp(X)| |p_(sum X)|² ≤ k||p||₂²: each distinct site of X contributes once, irrespective of multiplicity. Thus ||K||₁≤k||p||₂||q||₂ by the Hilbert–Schmidt product inequality. Removing the diagonal costs at most a factor two, since its trace norm is at most ||K||₁. Approximation by finitely supported coefficients gives (1) for arbitrary p,q∈ℓ²(kA); their Fourier product converges in L¹ by Cauchy–Schwarz.

If C is a matrix on any finite selection of A-sites with zero diagonal, then

    |Σ_(a,b) conjugate(C[b,a]) G[b,a]| ≤ k ||C||op ||p||₂ ||q||₂.     (2)

Here the factor is k because the diagonal correction drops out. Equivalently, the trigonometric mask having the matrix entries as weights on the native directed gaps acts, after orthogonal compression to kA, with operator norm at most k||C||op (taking conjugates or reversing gaps gives the adjoint convention). In particular arbitrary complex signs on a site graph are controlled by its actual operator norm. Testing with individual shifts alone gives no dimension-independent sum-of-singular-values estimate.

For equal pulses, all positive native gaps d have unique endpoints. The off-diagonal Hilbert–Schmidt sum is therefore twice Σ_(d>0 native) |G(d)|². It is also bounded by ||U_p U_p*||²_HS ≤ k²||p||₂⁴, so the positive-lag squared sum is at most k²||p||₂⁴/2.

## Sharp constants and the support of the identity

Take any n-site ordinary B_h row, n>k, and put unit weights on the sums with k distinct sites, zero on all other sums. Its energy is binom(n,k). Every off-diagonal entry of G is binom(n−2,k−1): the residual consists of k−1 sites avoiding both endpoints. Dividing by the energy, the trace norm in (1) is exactly 2k(n−k)/n. Testing (2) against the matrix with all off-diagonal entries 1/(n−1) gives normalized value k(n−k)/(n−1), tending to k. The same examples give the limiting sharp coefficient k²/2 in the positive-lag squared bound. Arbitrarily large finite B_h rows exist, for example radix h+1 powers.

At h=3, for a Sidon source A the matrix identity itself characterizes B₃, already using real pulses of weight one on precisely two pair sums. For a wrong triple equality cancel common entries; Sidon implies no entries were common. Choose one endpoint from each side and put the two frequencies at the sums of the remaining two sites on their respective sides. Their difference is the native endpoint gap. The measured correlation there is one, while the two pair multisets have no common residual site, giving zero in the face formula. The same argument works at arbitrary h under B_(h−1). If a pulse uses only pair sums of an old subset F, every row and column of its K indexed by A outside F vanishes. The identical diagonal there gives exact orthogonality of all those exponentials simultaneously.

## A two-sided estimate for arbitrary pair pulses

Let p=q, H=||p||₂², and take any finite coefficient vector f on A with associated polynomial F. Then

    (H/h!) ||f||₂² ≤ ∫ |P(t)F(t)|² dt ≤ h H ||f||₂².                (3)

The upper estimate is Cauchy–Schwarz at each physical h-sum: there are at most h ways to distinguish one site from the unique multiset. For the lower estimate identify coefficients with the homogeneous degree-k polynomial in independent site variables, each monomial representing its multiset. B_h identifies the norm squared after multiplying by the linear form with the sum of squared monomial coefficients of the product; there are no additional arithmetic identifications.

In the symmetric tensor representation a coefficient p_α is divided equally among its binom(k;α) ordered tuples. Its squared tensor norm is Σ_α |p_α|²/binom(k;α) ≥ H/k!. Denote the resulting symmetric tensor by u. When averaging the k+1 possible positions of f in f⊗u and taking the inner product with f⊗u, the unswapped term is ||f||₂²||u||²; each of the other k terms is the nonnegative squared norm of the contraction of u with f in one position. The squared tensor norm of the symmetrization is thus at least ||f||₂²||u||²/(k+1). The squared unweighted monomial norm of the product dominates its squared tensor norm, giving (3). This is the degree-one case of the classical Bombieri product inequality. See Beauzamy, Bombieri, Enflo and Montgomery, *Products of polynomials in many variables*, https://doi.org/10.1016/0022-314X(90)90075-3 .

For h=3 this says that every pair-sum pulse with nonzero energy gives a system of exponentials on all of A whose squared norms under the normalized intensity are between one sixth and three times the original squared coefficient norm. In addition its Gram operator has the trace-class deviation in (1). The lower constant in (3) is not asserted optimal.

## Verification and relevance to the original problem

NativeGapGram.lean proves the all-order characterization by unique residual multisets, uniqueness up to permutation, the converse from the preceding order, and specialization to ListTripleBridge.Unique. The separately importing audit and complete kernel receipt are at 068736f83f1a9abb5ca84515947bc35b219d483e. The analytic estimates here have written proofs.

The independent checker uses integer real and imaginary parts, and evaluates the physical Fourier coefficient without looking at the residual-multiset formula. It checks 800 entries of genuinely mixed matrices, 160 product norms, and 230,120 native two-frequency probes on 4,050 distinct normalized Sidon rows. The latter split into 788 B₃ and 3,262 non-B₃ examples, with exact agreement with direct triple counting. It also checks finite sharpness constants as rational numbers. See checks/check_native_gap_gram.py and receipts/native-gap-gram-checks.json.

For the cubic question any proposed contradiction based on order-two Fourier pulses must violate (1) or (2) on actual old differences, or use further information. The bounds hold on different scales and shells simultaneously with the same constants, but the existence of an arbitrary positive lower cubic count does not here force that violation. The unrestricted zero-liminf conclusion remains open.
