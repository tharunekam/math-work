# A fourth-energy bound for separated Fourier profiles of interval B3 sets

Worker: w34 / Erdos241.erdos_241. Date: 2026-12-04.
Status: written interval theorem and consequences. This is a necessary structural restriction, not a new numerical density bound or a solution of the target asymptotic. No assertion of literature-wide novelty is made. There is no Lean verification claim for this note.

## 1. Statement

Let N_j tend to infinity and let A_j be B3 subsets of [1,N_j] with repeated summands permitted. Write m_j=|A_j| and assume m_j^3/N_j -> lambda with 0<lambda<infinity. For each j choose a fixed finite number r of circle frequencies theta_{i,j} such that

N_j ||theta_{i,j}-theta_{k,j}|| -> infinity  if i != k,   (1)

where ||.|| denotes distance to the nearest integer. Neither the frequencies nor their denominators are required to be fixed. On [0,1] define the complex measures

sigma_{i,j} = (1/m_j) sum_{a in A_j} exp(2 pi i a theta_{i,j}) delta_{a/N_j}.

Their total variation is at most 1. Pass to a common subsequence on which they converge weakly against continuous functions to complex measures sigma_i. For a complex measure sigma set

I2(sigma) = integral_R |hat(sigma)(z)|^4 dz,

with real-line transform hat(sigma)(z)=integral exp(-2 pi i z x) dsigma(x).

THEOREM. The mutually separated profiles share a single budget:

lambda sum_{i=1}^r I2(sigma_i) <= 2.                      (2)

In particular every displayed energy is finite. Including theta_1=0 makes sigma_1 the ordinary probability profile mu of A_j. This common budget is strictly more informative than allocating the bound 2 to each frequency separately.

## 2. Positive smoothing retaining every selected frequency

For an integer H>=1 let

b_H(n) = (1-|n|/H)_+ / H    (n in Z).

It is a probability supported on |n|<H, with nonnegative Fourier transform everywhere, since it is the autocorrelation of H^(-1)1_{0,...,H-1}.

For integer D>=1 use the circle Fejer kernel

P_D(t) = D^(-1) |sum_{k=0}^{D-1} exp(2 pi i k t)|^2.

Its Fourier coefficients are (1-|k|/D)_+, all nonnegative. It obeys 0<=P_D<=D and the exact identity

P_D(t)(1-cos(2 pi t)) = (1-cos(2 pi D t))/D.             (3)

Equation (3) holds also at integers by continuity.

For a finite list theta_1,...,theta_r, not necessarily separated at this stage, define the integer kernel

w(n) = b_H(n) product_i P_D(n theta_i),   Z = sum_n w(n),   kappa(n)=w(n)/Z.

The unnormalized Fourier transform of w is a nonnegative linear combination of translates of hat(b_H), hence real and nonnegative. At zero the term with every harmonic index zero contributes 1, so Z>=1. Similarly, if the factor at index i is omitted, its resulting normalizer Z_{-i} obeys 1<=Z_{-i}<=Z: the zero coefficient of P_D is 1 and all additional shifted transforms are nonnegative. Consequently

kappa>=0,   sum kappa=1,   supp(kappa) subset (-H,H),
max kappa <= D^r/H.

By (3), evenness, and the nonnegativity of the Fourier transform of the product leaving out i,

Z (1-hat(kappa)(theta_i))
 = (Z_{-i} - hat(w_{-i})(D theta_i))/D
 <= Z_{-i}/D <= Z/D.

Thus for every selected frequency, without any aliasing assumption,

hat(kappa)(theta_i) >= 1-1/D.                            (4)

For any real x, by support and total mass,

|hat(kappa)(theta_i+x/N)-hat(kappa)(theta_i)|
 <= 2 pi H |x|/N.                                        (5)

When theta_i=0 the exact value at the center is 1, but (4) suffices.

## 3. Integer signed-fiber energy bound

Use unnormalized integer convolution, reflection tilde(f)(n)=f(-n), and Fourier transform on the circle. Write a=1_A and F(theta)=sum_{n in A} exp(2 pi i n theta). For

g=a*a*tilde(a),

signed uniqueness under B3 implies g(n)<=2+2m 1_A(n); the bound off A is 2. Let K=kappa*kappa*tilde(kappa)*tilde(kappa). It is an even probability with max K <= max kappa. By convolution expansion and Parseval,

integral_T |F(theta)|^4 |hat(kappa)(theta)|^4 dtheta
 = sum_{n in A} (g*K)(n)
 <= 2m + 2m^3 ||kappa||_infty
 <= 2m + 2m^3 D^r/H.                                     (6)

This step explains why smoothing is possible even with multiple frequency peaks: r and D are held fixed while A grows.

## 4. Passing to the simultaneous profiles

Take H=H_j integer with m_j^2/H_j ->0 and H_j/N_j ->0; such a choice exists because m_j^3/N_j has a finite positive limit. Fix integers r,D>=2 and a real R>0. Condition (1) makes the arcs theta_{i,j}+[-R/N_j,R/N_j] pairwise disjoint for all sufficiently large j. Circle endpoints are interpreted modulo 1.

At theta=theta_{i,j}+z/N_j,

F_j(theta)/m_j = integral exp(2 pi i z x) dsigma_{i,j}(x)
 -> hat(sigma_i)(-z).

This is pointwise at every fixed z and is bounded by 1. By (4)-(5), on each displayed arc hat(kappa)>=1-1/D-o_R(1). Integrate over the union, substitute z=N_j(theta-theta_{i,j}), multiply (6) by N_j/m_j^4, and pass to the limit. Dominated convergence on [-R,R] gives

(1-1/D)^4 sum_i integral_{-R}^R |hat(sigma_i)(z)|^4 dz <= 2/lambda.

Take R->infinity and then D->infinity to prove (2). For one frequency the same proof uses r=1; an empty list is trivial. A countable list with pairwise separation and jointly selected subsequential weak limits satisfies the corresponding sum inequality by applying (2) to each finite prefix.

No principal atom has been subtracted. The integrals on the left are real-line limits of disjoint shrinking arcs of the integer Fourier circle. The integer smoothing and real-line limiting transforms play distinct roles.

## 5. Quantitative consequences for large coefficients

For any complex measure sigma supported on [0,1] with finite I2, sigma*sigma has an L2 density by the measure version of Plancherel; equivalently mollify and use the bounded L2 norms to obtain the density. This density is supported on [0,2] and has total mass sigma([0,1])^2. Thus Cauchy-Schwarz yields

I2(sigma) >= |sigma([0,1])|^4 / 2.                       (7)

Unlike the nonnegative scalar variational bound, (7) is valid with arbitrary complex phases.

Let c_* denote the infimum of ||mu*mu||_2^2 over probability measures supported on [0,1], equivalently the usual nonnegative unit-mass density infimum after smoothing and spatial rescaling. For the central profile I2(mu)>=c_*. Assume N_j||theta_j||->infinity and |F_j(theta_j)|/m_j->epsilon. Compactness and (2),(7) then imply

lambda (c_* + epsilon^4/2) <= 2.                          (8)

If in addition N_j||2 theta_j||->infinity, the central, theta_j and -theta_j arcs are mutually separated. The two noncentral profiles are conjugate measures with equal energies, so the stronger bound is

lambda (c_* + epsilon^4) <= 2.                            (9)

The additional separation cannot be omitted near the order-two frequency 1/2. More generally, separated noncentral peaks with limiting normalized amplitudes epsilon_i satisfy

sum_i epsilon_i^4 <= 2(2/lambda-I2(mu))
                   <= 2(2/lambda-c_*).                    (10)

The same argument applies along subsequences achieving a limsup, extracting phases and measures there. For example (8) gives an explicit amplitude gap whenever lambda is near the old scalar upper threshold; it does not assert that a noncentral large coefficient must exist.

## 6. Stability at the scalar threshold

If lambda=2/c_*, then I2(mu)=c_* for every weak limit of the ordinary spatial profiles, and every profile separated from zero in the sense N_j||theta_j||->infinity must have zero fourth energy. A finite complex measure with zero fourth Fourier energy vanishes, since its transform is continuous and determines the measure. Therefore

(1/m_j) sum_{a in A_j} phi(a/N_j) exp(2 pi i a theta_j) -> 0       (11)

for every continuous spatial weight phi on [0,1] and every such sequence of frequencies. A contradiction-subsequence argument gives the equivalent uniform formulation for phi=1:

lim_{R->infinity} limsup_{j->infinity}
 sup_{N_j||theta||>=R} |F_j(theta)|/m_j = 0.              (12)

If the large-frequency set is empty, its supremum can be taken as zero. Distinct bounded values of N_j theta_j on the principal-scale cluster are part of one spatial profile; they are not counted as separate profiles.

For any fixed modulus q, Fourier inversion on Z/qZ applied to (11) shows that every residue class carries exactly 1/q of every limiting spatial profile (tested against continuous phi). This includes equality of the two parity subprofiles, not just equality of their scalar masses. For moving moduli q_j=o(N_j), (12) gives uniform decay of each nontrivial normalized character coefficient; it does NOT by itself give total variation equidistribution across an unbounded number of residue classes.

Similarly, if finitely many moving phases theta_{1,j},...,theta_{d,j} satisfy N_j||sum k_i theta_{i,j}||->infinity for every fixed nonzero integer vector k, along each subsequence on which the ordinary spatial profiles converge weakly to mu, (11) and trigonometric approximation give the joint limit mu times Haar probability on the d-torus. This is conditional on saturation of the scalar threshold.

For an arbitrary fixed positive lambda, (10) bounds the number of mutually separated spectral profiles in the precise diverging sense (1) with normalized amplitude at least a fixed epsilon>0. For a given sequence, one cannot extract more than 2(2/lambda-c_*)/epsilon^4 noncentral such profiles together with the central one. This is a bound for mutually separated clusters, not a bound on the number of individual points in a narrow frequency arc.

## 7. What is still needed

A saturated or near-saturated sequence is forced to be pseudorandom at frequencies outside the principal 1/N scale. To improve the scalar density constant by this route one must prove a conflicting noncentral oscillation, or exploit additional microscopic information in the Fourier-uniform case. Neither follows from (2) alone: no B3 sequence attaining lambda=2/c_* is constructed or asserted to exist.

The analysis is an interval statement. It should not be confused with the odd finite-group doubled-frequency Gram in RESEARCH_TWO_FREQUENCY_GRAM.md or the arithmetic subleading hole lower bounds in RESEARCH_ODD_GROUP_SIGNED_HOLES.md and RESEARCH_UNBOUNDED_ODD_GROUP_HOLES.md. The coefficient-one interval root remains open.

For background, White's "An optimal L2 autoconvolution inequality", https://doi.org/10.4153/S0008439523000565 , derives the existing scalar interval bound. Fourier uniformity for extremal ordinary Sidon sets (h=2) is studied in Ortega and Prendiville, "Extremal Sidon Sets are Fourier Uniform, with Applications to Partition Regularity", https://doi.org/10.5802/jtnb.1239 . Neither background citation is being used as a proof of the moving-frequency B3 profile inequality above.
