# Independent final review of the modular-energy argument

Reviewer: audit_prs. Date: 2026-12-04.

Original reviewed note: math-work commit fac77e3b29c9f8c4c8a709d546b297b212020981, RESEARCH_MODULAR_ENERGY.md.
Corrected note independently reread: commit 114fd5c979929624c256fbdc418b95893bb42900.
Corrected-note SHA256: 0bef7a9ee1d77dc04bc50bcd315d9e3301170c69a36474b57ab49bdf5504bd8c.

## Verdict and scope

The review found two missing qualifications in the original written argument. One produced a concrete counterexample to the fixed-profile corollary; the other made the scalar variational comparison literally too broad. Root applied both corrections in the version identified above.

After those corrections, I found no remaining substantive gap in exact tensorization (T), the finite smoothing inequality (F), its growing-modulus consequence (G), or the conditional occupancy consequence (O). The weak-limit alternative and the critical-scale obstruction are valid with the explicit kernel qualifications recommended below.

This is an independent written mathematical review, supported by bounded exact-arithmetic stress tests. It is not a Lean verification of the analytic theorem, an optimal-constant computation, a novelty assessment, or a solution of Erdos241.erdos_241. The scalar Lean envelope assumes its analytic inequality as an explicit premise.

## 1. Actual findings and counterexamples

### 1.1 Growth is necessary in the fixed-profile corollary

The original Section 5 assumed m_j^3/N_j -> Lambda > 0 and convergence of residue proportions, but did not state N_j -> infinity. Constant sequences then contradict the asserted conclusion.

Take A_j={1,2}, N_j=2, and fixed Q=3 for every j. The four unordered triples with repetition have distinct sums 3,4,5,6, so this is a B3 set. Here m=2, Lambda=4, E_Q(A)=6, and E4(rho)=6/16=3/8. Therefore

    Lambda Q E4(rho) = 9/2 > 4 >= 2/c_*,

where the last inequality uses c_* >= 1/2.

The corrected hypothesis N_j -> infinity fixes the problem: together with the positive finite limit Lambda, it implies m_j -> infinity and Qm_j/N_j -> 0 for fixed Q. The counterexample does not satisfy Qm<=N, so it never contradicted finite (G).

### 1.2 The scalar variational competitor needs the same support

The original sentence quantified over every nonnegative finite-energy measure nu of mass b. Its variational inequality is justified only when nu is supported in the interval defining the scalar minimizer.

For a concrete failure without that qualification, let gamma be any finite-energy minimizing probability measure on [0,1], and let nu be uniform probability measure on [3,4]. Then nu has finite scalar energy. The pairing T_gamma(nu) equals the L2 inner product of gamma*gamma and gamma*nu. Their supports lie in [0,2] and [3,5], respectively, so T_gamma(nu)=0. This cannot be at least c_*>0.

The corrected note explicitly restricts nu to [0,1]. Every competitor component in the tensorization application satisfies that restriction after the common translation and dilation. This correction does not change (T).

## 2. Exact tensorization: independent checks

The weak compactness argument is appropriate in the space of probability measures on the compact interval, rather than in an unjustified weakly compact subset of L1. Fourier transforms converge pointwise under weak convergence. Fatou applied to the fourth powers gives lower semicontinuity, and the uniform probability measure supplies a finite-energy comparison. Thus a finite-energy minimizing measure exists.

The identification of the measure infimum with the nonnegative-density infimum is sound. Convolution with a nonnegative compactly supported approximate identity multiplies the Fourier transform by a function bounded by one and tending pointwise to one. The finite original fourth-power integral provides domination. Rescaling an interval of length 1+2delta to length one multiplies energy by 1+2delta, which tends to one. This does not require the minimizing measure itself to have a density.

For a finite-energy competitor nu on the common interval, Holder makes the quartic directional derivative legitimate. No evaluation of a possibly undefined pointwise potential on a singular measure is needed.

I checked the vector derivative independently by expanding the four group indices. Its coefficient at component r is

    C_r = sum_{c,d in G} rho_c rho_d rho_{c+d-r}
        = (rho*rho*tilde(rho))(r).

It is nonnegative. This agrees with the stated character-Plancherel expression and confirms that no extra Q factor belongs in the derivative. At the common-profile point the derivative is exactly

    4 sum_r C_r [T_gamma(f_r)-rho_r c_*].

Finite joint energy gives finite scalar energy of each component because f_r*f_r is a nonnegative measure dominated by the joint convolution component at 2r. That component has an L2 density, so the dominated measure also has an L2 density. This validates all scalar pairings used in the derivative.

Convexity follows from the finite-group Fourier representation as a sum of fourth powers of norms of linear transforms. The nonnegative directional derivative therefore proves global minimality. Common scalar profiles attain the bound among the allowed measures. I found no need for additional absolute continuity or positivity assumptions beyond those stated.

## 3. Finite smoothing and normalization

I checked the powers of m, Q, and H separately:

- The signed triple density contributes m^(-3), and integration against f_r adds m^(-1).
- Q-periodization of the box density is 1/Q almost everywhere when Q divides H. Convolution with probability densities preserves this identity by Tonelli. Almost-everywhere equality is already sufficient for the subsequent integrals.
- The pairing of eta_H shifted by a with kappa_H shifted by d is K_H(a-d).
- The same-residue pair count is m^2 E2(rho), not m E2(rho).
- Multiplying the joint-energy estimate by Qm^3 produces exactly the displayed finite inequality (F).

The nonnegative coefficient 2m-3 requires m>=2 for the replacement of every K_H(a-d) by its maximum. The note states that hypothesis. The common support length N+H is a valid, slightly relaxed bound.

The finite replay uses the exact box-kernel formula

    B_H(z) = (2H-|z|)_+^3 - 4(H-|z|)_+^3 = 6H^4 K_H(z).

If S is the sum of B_H(a+b-c-d) over congruent ordered pair sums and T is its same-residue a-d sum, the physical upper bound is precisely

    Q S <= 12 H^4 m + Q(2m-3) T.

This is the physical inequality checked in the 19,200 finite cases. It does not involve the unknown value of c_*.

## 4. Uniform error and limiting arguments

The rounding choice H=Q ceil(N epsilon/Q) obeys H>=N epsilon and H/N<=epsilon+epsilon^4/m<=3epsilon/2. Positivity of Q, m, and N makes H positive; the algebra lemma's allowance epsilon=0 is a harmless extension of its scalar domain.

The identity E4(rho)=sum_t (rho*tilde(rho))(t)^2 gives E2(rho)<=sqrt(E4(rho)). Substitution into (F) produces the stated factor sqrt(QmN)/H multiplying Y. I found no lost power of m or Q.

The numerical envelope checks exactly:

    Y^2 <= 10+(20/3)Y implies Y<=8;
    (1+3epsilon/2)(2+4epsilon Y/3)
      <= 2+(89/3)epsilon;
    (89/3)/c_* <= 178/3 < 60.

No positive lower bound on m^3/N is used in this finite calculation.

For the weak-measure alternative, the rigorous interpretation is to define the empirical components, pass to a jointly weakly convergent subsequence, and test with nonnegative compactly supported continuous functions. Compact support makes the convolution limits valid. The residue-class Riemann sums have coefficient 2N/(Qm^3), while the exceptional contribution is bounded by (2m-3)/m^2 times the test function's supremum, hence vanishes.

Smoothing all limiting components by a common nonnegative smooth probability density produces actual densities. The triple cap survives convolution, the support length is 1+2delta, and the energy inequality can be applied before letting delta tend to zero. There is no need to assert convergence of the original singular energy or to integrate an almost-everywhere cap against a singular measure.

## 5. Weighted occupancy and the critical profile

The two trivial ordered-pair matchings overlap only when both entries coincide. Their weighted contribution is exactly 2(sum rho_r^2)^2-sum rho_r^4.

Expanding the Rademacher fourth moment gives the displayed identity for Phi. Both terms in that decomposition are convex. Jensen is applied to the symmetric quartic Phi, not to E4 itself; arbitrary coordinate permutations need not preserve group additive energy, but the proof does not require them to do so. The minimum of Phi on the probability simplex is therefore 2/k^2-1/k^3. The rearrangement to (O), including the factor 30c_*, is correct.

For the critical-profile claim, I used the B2 definition with repeated summands allowed and injectivity of reduction. Every congruent ordered pair equality is then one of the two trivial matchings, so its integer displacement is zero. Expansion gives exactly

    E_G(f) = (2m^2-m)/m^4 * ||kappa*kappa||_2^2,

and the exceptional contribution is exactly

    (2m-3)/m^3 * ||kappa*kappa||_2^2.

For a finite-energy kernel their ratio is (2m-3)/(2m-1), which tends to one. The scalar support lower bound c_*/H is stronger than c_*/(N+H), making the tensor comparison automatic under this profile. The claimed obstruction for a common smoothing kernel is justified. It does not exclude residue-dependent constructions or other arguments using additional B3 compatibility, and the note does not claim otherwise.

## 6. Minor wording tightenings recommended

1. In the weak-limit alternative, write “a common nonnegative smooth probability density supported in [-delta,delta]” rather than leaving “probability kernel” open to a singular measure. Explicitly naming the weak-limit subsequence and compactly supported test functions would also make the interpretation unambiguous.

2. In the critical-scale discussion, qualify the relative-leading-energy statement with “for kernels with finite ||kappa*kappa||_2^2.” The energy equality can be interpreted in the extended sense for a Dirac kernel, but an infinity/infinity ratio is not meaningful. All finite smoothing kernels used in (F) satisfy the qualification.

These clarify auxiliary arguments; neither changes the finite theorem, its constants, or the root target.

## 7. Primary-source normalization check

The published White paper defines its family as nonnegative unit-mass L1 functions on [-1/2,1/2]. Thus its mu_2^2 matches the note's scalar constant after translation and the proved density approximation. The published version is important: arXiv 2210.16437v1 displays a broader real-valued admissible family without the nonnegativity restriction. The journal version resolves that convention issue.

- Ethan Patrick White, “An optimal L2 autoconvolution inequality,” Canadian Mathematical Bulletin 67 (2024), 108-121. DOI: 10.4153/S0008439523000565.
  https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/an-optimal-l2-autoconvolution-inequality/8D109D51F271CC78EBDA2C99FB35612D
- Andrew Rechnitzer, “The first 128 digits of an autoconvolution inequality,” arXiv:2602.07292, Theorem 1. Its nonnegative length-one normalization agrees, and the stated rigorous endpoints share the reported prefix. I did not reproduce the high-precision certificate.
  https://arxiv.org/pdf/2602.07292
- Hisatsuga, Miyazaki, and Pohoata, arXiv:2611.03609, Proposition 2.1 and Theorem 1.1. The squarefree-modulus product and fixed-family hypotheses match the note. The fixed-Q-then-enlarge-Q order avoids an unjustified interchange of limits.
  https://arxiv.org/pdf/2611.03609

## 8. Durable replay scope and result

The companion modular-energy-replay.js was executed in the functions.exec V8 isolate. It is also a standalone CommonJS module with a documented Node reproduction command. The receipt distinguishes the actual isolate execution from that reproduction command.

The exact replay enumerated all 1,093 subsets of {1,...,13} of cardinality at most four. It identified 314 B3 sets, including empty and singleton sets, and used the 300 sets of cardinality at least two for the finite smoothing comparisons.

Results: 19,200 set/modulus/smoothing cases; 4,800 occupancy cases; 8,280 injective modular-Sidon cases; and 5,440 separate rational samples of periodization. There were zero failed checks.

All kernel numerators and inequality comparisons use BigInt. Besides the physical upper bound, the replay checks the independently grouped signed-triple convolution identity, the maximum of the box kernel, both occupancy inequalities, and the exact modular-Sidon formulas.

Its lower energy test uses only the universal constant 1/2:

    (N+H) S >= 3 H^4 E_Q.

It does not test (T) at the unknown optimal constant and does not compute or certify c_*. Finite samples of periodization are a sanity check, not its general proof. The general analytic assertions are supported by the independent mathematical review above, not by extrapolation from these enumerations.

## Final scope

The two concrete original defects are corrected. With the minor explicit kernel qualifications, the note is a coherent written conditional restriction on B3 sets. The missing unconditional occupancy theorem or critical-scale improvement remains missing. No coefficient-one root theorem follows from this review.
