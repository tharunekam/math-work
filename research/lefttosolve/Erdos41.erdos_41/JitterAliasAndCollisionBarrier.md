# Exact alias transport and broad independent-jitter collision obstruction

Written mathematics, not a pinned Lean certificate and not a solution of the unrestricted root. This extends JitteredSpectralNullAvoidance.md in a different direction: determine the actual atoms after safe jitter, and show why sufficiently broad independent jitter cannot simply replace it in the linear-collision extraction. The underlying parent is assumed genuinely B3 throughout.

## 1. Exact atomic spectral transport

Let A=(a_i) be any increasing ordinary B3 integer row. Fix 0<delta<=1, eta=delta/12, and alpha in [3+delta/2,3+3delta/4]. As in JitteredSpectralNullAvoidance, set b_i=floor(alpha a_i+U_i), with independent uniform U_i in [0,eta]. Every realization is genuinely B3, because the range of b_i-alpha a_i has length at most 1+eta, and 3(1+eta)<alpha. Assume a_i<=D i^3 when invoking a positive principal atom, not in the atomic transport itself.

Write e(x)=exp(2 pi i x), F_n(s)=sum_{i<=n}e(s a_i), and let
  mu_n(ds)=n^(-3)|F_n(s)|^6 ds
on R/Z. On any deterministic subsequence on which mu_n converges weakly to mu (it exists since mass <=6), denote its countable set of atoms by E and m(omega)=mu({omega}). Fix representatives of omega in [0,1).

Exclude the countable set of slopes satisfying
  alpha(k-l) = omega-omega' mod 1
for k,l distinct integers and omega,omega' in E; also exclude rational alpha. This is a full Lebesgue-measure choice, made relative to the fixed original subsequence. For such alpha and almost every independent jitter realization, there is a further subsequence along which the actual transformed sixth-moment measures converge to nu, and their ENTIRE atomic spectrum is given by
  nu({t}) = (1/alpha) |sinc((omega+j)/alpha) sinc(eta(omega+j)/alpha)|^6 m(omega),
  t = (omega+j)/alpha mod 1, omega in E, j in Z,
with zero mass at all other points. Here sinc(x)=sin(pi x)/(pi x), sinc(0)=1. All displayed aliases are distinct, except that an alias with a zero coefficient carries zero mass. In particular no other atom can superimpose at the principal point.

Proof: with t in [-1/2,1/2] (use any local lift near a circle endpoint), the conditional mean G_n(t)=E_U sum e(t b_i) equals
  sum_{k in Z} c_k(t) F_n(alpha(t+k)),
  c_k(t)=[integral_0^1 e(-(t+k)v)dv] [eta^(-1) integral_0^eta e((t+k)u)du].
The Fourier expansion and uniform absolute summability are proved directly in JitteredSpectralNullAvoidance. The modulus of c_k(t) is exactly |sinc(t+k) sinc(eta(t+k))|. For |k| large it is O_eta(k^-2). Each scaled component n^-1/2 F_n(alpha(t+k)) has bounded L6 norm on a circle-length lift, uniformly in k,n, by covering the interval in s by periods and using the exact B3 sixth moment. Thus the L6 norm of the tail |k|>K of n^-1/2 G_n is O_eta,alpha(1/K), uniformly in n.

For fixed k, the measures
  n^-3 |c_k(t) F_n(alpha(t+k))|^6 dt
converge locally weakly to the pullback of mu by t -> alpha(t+k) mod 1, weighted by |c_k(t)|^6/alpha. To see this, work on any sufficiently small open interval on which that map has a single inverse branch, integrate a continuous test with compact support there, and change variables s=alpha(t+k). In particular the mass at t_0 is |c_k(t_0)|^6 m(alpha(t_0+k) mod 1)/alpha. Use intervals with boundary of zero measure for the finitely many component limits when taking shrinking-interval norms. The exclusion of slopes means at most one index k at any t_0 has positive component atom. For finite sums the triangle and reverse triangle inequalities in L6 on a shrinking interval show that the local sixth-root mass tends to precisely that of the single contributing component, or zero if none. The uniformly small infinite tail gives the same conclusion for G_n by letting K tend to infinity after the local limit. This is an argument about atoms only: overlapping diffuse components need not have additive densities.

For completeness remove conditional mean noise without assuming independence of phases of the original sites. Let Z_n(t)=sum_i e(t b_i)-G_n(t). At each t the centered terms are independent and bounded by 2. Expansion of the eighth absolute moment shows that only index patterns with no singleton survive, so E_U |Z_n(t)|^8<=C n^4 uniformly in t,alpha. Integrating over t gives E_U ||n^-1/2 Z_n||_8^8<=C. Fatou on the chosen deterministic original subsequence implies that almost surely the liminf of these nonnegative norms is finite. Choose a further subsequence with bounded L8 norm; along it the actual transformed measures have a weakly convergent further subsequence because B3 gives mass <=6. On every interval I, Holder gives ||n^-1/2 Z_n||_{L6(I)}<=C(U)|I|^(1/24). Hence its local sixth-root mass vanishes uniformly as I shrinks. Comparing the actual and mean L6 norms, and using the finite-component argument above with endpoints avoiding atoms, proves the exact formula at every t_0 of that limit simultaneously. No assertion is made for all subsequences. This also proves the existence of the claimed subsequence without interchanging a supremum over frequencies with expectation.

## 2. Universal total atomic mass factor

Put
  f(x)=|sinc(x) sinc(eta x)|^6,
  kappa_eta=integral_R f(x) dx.
The periodic continuous function
  P(w)=alpha^-1 sum_{j in Z} f((w+j)/alpha)
is identically kappa_eta, not just bounded. Indeed f decays as O_eta((1+|x|)^-12), so the series converges uniformly and its m-th Fourier coefficient is the ordinary real Fourier transform of f at alpha*m. The Fourier transform of f is the convolution density of six independent uniforms of width 1 and six of width eta, all centered at zero; this follows by the Fourier transform of a uniform interval and Fourier inversion. Its support is [-3(1+eta),3(1+eta)]. Since alpha>3(1+eta), every nonzero coefficient of P is zero. The constant coefficient is kappa_eta. This proves the periodization identity without any convergence issue at the support boundary.

Summing the distinct aliases, the exact atom formula consequently gives
  nu_atomic(T) = kappa_eta mu_atomic(T),
  nu({0}) = mu({0})/alpha.
Here atomic(T) means the sum of all point masses. Neither equality asserts anything about the distribution of the diffuse part. In fact 1/2<kappa_eta<=11/20 for 0<eta<=1/12. Let g be the density of the sum of six centered width-1 uniforms. By elementary inclusion-exclusion of the simplex volumes (differentiate the distribution function),
  g(x) = 11/20 - x^2/2 + x^4/4 - |x|^5/12  for |x|<=1.
The sum Y of six centered width-eta uniforms lies in [-1/4,1/4]. Thus kappa_eta=E[g(Y)] is between 11/20-1/32-1/(12*4^5)>1/2 and 11/20, using x^4/4<=x^2/2 on this interval. An exact rational expression, also useful for audit, is
  kappa_eta = [sum_{i,j=0}^6 (-1)^(i+j) C(6,i) C(6,j) (3+3eta-i-j eta)_+^11] / (11! eta^6).
This is the same simplex formula for twelve unequal widths.

If the parent has bounded cubic price, mu({0})>0: on a sufficiently small arc of width comparable to n^-3 the n site phases lie in an arc of width <=pi/2, giving a positive lower mass independent of n. Therefore the ratio of total atomic mass to principal mass is multiplied by alpha*kappa_eta>3/2, not decreased, by this safe generic jittered dilation. The same holds at every finite iteration when a new generic slope is chosen relative to the preceding limit and a further subsequence is taken. The absolute atomic mass decreases, but the principal atom decreases faster. In particular even if the original has ONLY a principal atom, the transformed limit has dense nonprincipal atoms: all t=j/alpha mod 1 for j nonzero have positive weight for a generic alpha (exclude additionally the countably many alpha with eta*j/alpha a nonzero integer). The first alias at 1/alpha has mass exactly
  (mu({0})/alpha) sinc(1/alpha)^6 sinc(eta/alpha)^6.
The prescribed-null-avoidance theorem is consistent with this: the dense alias locations depend on alpha. This explicitly prevents improving that theorem into a generic atomless-off-zero normalization by this transformation or finite generic iterations.

There is also a deterministic version of the first-alias obstruction which does not use any subsequence selection for noise. For ANY bounded errors b_i-alpha a_i in one interval of length <=1+eta, the phases at t=1/alpha all lie in an arc of width <2pi/3. If b_i are nonnegative and b_i<=C n^3 for i<=n, this remains an arc of width <=5pi/6 after rotation to its center for |t-1/alpha|<=1/(24 C n^3) (enlarging C if necessary). The real part of the rotated sum is at least n cos(5pi/12). This shrinking interval carries normalized sixth mass at least cos(5pi/12)^6/(12 C). Every weak limit has an atom at 1/alpha of at least this positive size, by closed-neighborhood portmanteau. The deterministic lower bound applies to arbitrary correlated or adversarial errors within the safety interval.

## 3. Broad independent integer noise creates cubic primitive collision cost

The other natural route is to increase the independent jitter amplitude enough to smear aliases. The following is a genuine obstruction for broad independent lattice jitter, not a statement about every intermediate distribution.

Let A=(a_i) be any genuinely B3 increasing nonnegative integer row, a_i<=D i^3. Let W be an integer with W+1>=144D and W>=1, and q>=1 an integer. Suppose independent integer random variables U_i take values in a common fixed bounded interval, and for some integer c and p>0,
  P(U_i=c+q j) >= p for every i and j=0,...,W.
Their laws need not be identical. Then with probability one, after removal of a deterministic finite initial segment, the row b_i=a_i+U_i is strictly increasing and nonnegative and has
  e_b(n) >= c_{p,W,D,q} n^3
for all sufficiently large n, where e_b(n) is the primitive collision-support count of LinearCollisionDensity.md. In particular this random perturbation does NOT give an O(n)-collision candidate for its extraction theorem. The claim concerns the whole perturbed row, not a subsequence selected using the noise.

Proof. True B3 implies unique positive differences (pad equal pair sums with a common site). Every fixed bound on gap size therefore occurs at only finitely many pairs in the entire infinite row. The bounded shifts can be applied after a deterministic finite prefix past all pairs with gap at most the diameter of the noise support, making every realization increasing. Nonnegativity also holds eventually. We count squarefree triple sums on the first n original sites; removal of any fixed number of sites costs only O_W(n^2) of the candidates below, so the finite initial segment is immaterial.

Let L be the set of all unordered squarefree triple sums, size M=C(n,3)>=n^3/12 for n>=6, in [0,3Dn^3]. Separate the sums by residue mod q; within each residue partition their quotient into blocks of W+1 consecutive integers. At most 3Dn^3/(W+1)+q blocks are possible. For sufficiently large n this is <=M/2, by the stated choice of W. Summing C(k,2)>=k-1 in nonempty blocks shows at least M/2>=n^3/24 pairs of triple sums at differences in {q,2q,...,Wq}.

For each FIXED positive difference t the number of these pairs whose underlying triples share sites is at most n^2. If they share two sites, the remaining ordered site pair is unique by Sidon and the shared pair has at most C(n,2) choices. If they share exactly one site, the remaining signed two-pair comparison is proper. At a fixed offset t, any two proper pair comparisons sharing a positive site coincide: cancel that positive site and rearrange the remaining signed equation into equality of ordinary triples; the uncancelled positive site cannot equal its own two negative sites, so it must equal its counterpart and the negative pair then agrees. Thus the positive pairs of distinct proper comparisons are disjoint, and there are at most n/2 such comparisons. Multiplying by n choices of shared site proves the bound. There are W possible offsets, not Wq. Hence for sufficiently large n at least n^3/48 candidate pairs use six distinct sites (after deleting a fixed initial segment, reduce this bound by a constant factor or increase the sufficiently-large cutoff). This lower bound does not require that all these pairs come from the same bin: take ALL disjoint squarefree-triple pairs at those offsets, a nested family as n grows.

For each candidate let X_e indicate that the two b-triples have exactly equal sums. If the original gap is q j, prescribe five of its site jitters to equal c, and the sixth (on the smaller-sum side) to equal c+q j. This event has probability at least p^6, since the six sites are distinct. Thus E X, for X the number of activated candidate pairs, is >=p^6 n^3/48 for all sufficiently large n (the harmless finite-prefix adjustment can be absorbed by using 1/96 instead). A candidate is determined by its smaller triple and one of W offsets, hence at most W C(n,3) candidates. Each vertex belongs to at most 2W C(n-1,2)<=W n^2 candidates, because a triple through it has at most W larger and W smaller partners by original B3. The indicators of vertex-disjoint candidates are independent. The variance is therefore <=6W n^2 * W C(n,3)=O_W(n^5), using the trivial covariance bound by one. Chebyshev gives probability O_{p,W}(1/n) that X falls below half its stated expected lower bound. Borel-Cantelli on dyadic cutoffs, and monotonicity of the ALL-offset candidate family, give X>=c_p n^3 at every sufficiently large n almost surely. Each unordered six-site support contributes at most C(6,3)/2=10 pairs of squarefree triples. As tail b_i are distinct, each activated pair gives a genuine primitive support of a three-against-three relation in the sense of LinearCollisionDensity. Divide by ten and relabel the deterministic tail to obtain the claim.

This proof permits arbitrary fixed q, no uniform distribution beyond the stated positive probabilities, and only uses the original true B3 cap. The proper-pair cancellation is the same role-injectivity underlying earlier offset theorems, but here yields a nonvacuous lower bound on the actual primitive collision cost of a randomized transform. It gives no restriction on selecting one noise colour after the fact: a common constant-shift subrow is still B3. In particular it is not a proof that every noisy row lacks a positive-density independent subrow, and it does not justify ignoring the original exact collision-extraction equivalence.

## Remaining root

Safe bounded perturbations generically create nonprincipal aliases even from a purely principal atomic parent, with the exact relative-mass increase above. Sufficiently broad independent integer perturbations create cubic rather than linear primitive collision costs. The argument neither covers all correlated, adaptive or intermediate jitter laws nor proves any contradiction for the original A. To use the spectral route for the root one needs a transformation or multiscale cancellation beyond these two regimes, or a genuine original native-gap incompatibility. The actual zero-cell Schur source is unchanged; no fresh pinned compiler verdict is implied.

The companion checker uses exact finite arithmetic for the unequal-width density formula, the finite cyclic no-wrap analogue of periodization, and genuine integer B3 donors for the proper-pair, overlap, and noise-collision mechanism. Finite checks cannot verify the asymptotic spectral weak-limit or probability-one statements.
