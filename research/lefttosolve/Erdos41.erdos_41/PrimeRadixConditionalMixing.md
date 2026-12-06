# Conditional CRT mixing at almost all prime radices for arbitrary critical B3 rows

Written theorem, not a Lean certificate. This is a finite rational-frequency consequence of the sixth-moment restriction in B3TangentFourierRestriction.md, with a new conditional CRT and common-across-scales formulation. Unlike PrimeCutMatchingMixture.md it addresses *two-fold* sum/difference distributions rather than injectivity of the individual remainder map. It does not require Fourier flatness of a modular construction, a smooth rank profile, or stationarity.

## Exact finite bound

Let `F` be a finite integer B3 set of diameter N and let alpha be an arbitrary probability weight on F. Write c=sum_x alpha(x)^2. Fix an integer d>=1 and Q>=2, and a nonempty family S of s pairwise coprime integer radices q in [Q,2Q], each coprime to d. For each q identify Z/(dq) with Z/d x Z/q by CRT. Let alpha_{dq} be the projected probability law, U_q the uniform q-law, and let tilde mean reflection. Define

    E_q(alpha) = dq sum_{r,t} | (alpha_{dq}*alpha_{dq})(r,t)
                                - (alpha_d*alpha_d)(r)/q |^2.

The same number is obtained with the difference law alpha*tilde(alpha) in place of the sum law (including the corresponding base-d marginal). Then

    (1/s) sum_{q in S} E_q(alpha)
    <= (2dQ)^(1/3) [6(4dQ^2+40N)c^3/s]^(2/3).                 (1)

This measures discrepancy in units of the full uniform dq reference, *not* chi-square relative to the possibly vanishing base-d marginal. In particular the total variation error of the joint law from its actual base-d marginal times U_q is at most sqrt(E_q)/2. Equivalently this TV is the expectation, under the base-d pair-sum or difference law, of the TV of the conditional q-law from uniformity; zero-mass base residues can be ignored.

The mixed version is simultaneous: if beta is any other finitely supported probability measure (not necessarily supported on the same row), the squared discrepancy of alpha*beta, or alpha*tilde(beta), from its actual base-d marginal times U_q is at most sqrt(E_q(alpha) E_q(beta)). Thus if E_q is small for every member of a family of B3 rows, every mixed pair law of members is close to conditionally uniform at that same q. The rows need not be disjoint or have a B3 union.

## Proof with elementary separated sampling

Translate F to [0,N]; translation changes Fourier magnitudes by a unit phase only. Put f(t)=sum_x alpha(x) exp(2 pi i xt). Exact B3 uniqueness means every integer sum of three elements has at most six ordered representations, even when repetitions are permitted. If f^3=sum_z b_z exp(2 pi i zt), Cauchy on each fiber gives sum_z |b_z|^2 <= 6 c^3.

We use the following elementary sampling inequality rather than a sharp large-sieve constant. For a trigonometric polynomial h with frequencies in [0,L] and a circularly delta-separated set of points t_j, choose disjoint circular intervals I_j of length delta centered on those points. The fundamental theorem of calculus applied to |h|^2, then averaging the comparison over I_j, gives

    |h(t_j)|^2 <= delta^(-1) int_{I_j}|h|^2 + 2 int_{I_j}|h h'|.

Summation, Cauchy-Schwarz and Parseval give sum_j |h(t_j)|^2 <= (delta^(-1)+4 pi L) sum |h_hat|^2. The estimate applies also to a one-point family, and to any subset of a separated family.

For each q the characters nontrivial in the new coordinate correspond to t=z/(dq) modulo one with 0<=z<dq and q not dividing z. These fractions are distinct even across different q: in lowest terms their denominator has a nontrivial factor of q, which is coprime to d and to every other radix in S. Within a q their spacing is at least 1/(dq); across different q circular separation is at least 1/(dqq'). Hence the entire family is delta-separated for delta=1/(4dQ^2). Apply the sampling bound to h=f^3, L=3N, to obtain

    sum_q sum_{z mod dq, q not dividing z} |f(z/(dq))|^6
    <= 6(4dQ^2+40N)c^3.                                      (2)

By finite Parseval, E_q(alpha) is the sum of |f|^4 over exactly those characters: the subtraction removes the frequencies trivial in the q-coordinate. The modulus of the Fourier coefficient of the difference law equals that of the sum law. There are d(q-1) such terms. Hölder bounds E_q by [d(q-1)]^(1/3) times the two-thirds power of the corresponding sixth sum. Concavity of t^(2/3) and (2) yield (1). For mixed laws the Fourier magnitudes squared are |f|^2|g|^2; Cauchy on the same character set yields the mixed inequality. Finally Cauchy on the dq physical cells gives the TV bound. This argument is independent of any probabilistic model for the actual residues.

## Across logarithmically many critical scales

Suppose an infinite B3 counterexample has positive lower cubic density. For any predetermined finite family of critical blocks F_i of sizes m_i >= c0 X_i^(1/3), diameters <= C0 X_i, with X_i>=X, use uniform weights on each. More generally probability weights of collision mass <=C/m_i work. For primes q in [Q,2Q] not dividing d, the prime number theorem gives s comparable to Q/log Q whenever d is at most a fixed power of Q (excluding prime divisors of d removes only O(log d/log Q) primes). For each block (1) becomes, with constants depending only on the common critical constants,

    mean_q E_q(alpha_i)
    <= C (log Q)^(2/3) [(d/Q)^(1/3) + dQ/X^(2/3)].            (3)

For d<=X^eta, Q=floor(X^theta), 0<=eta<theta and eta+theta<2/3, this is a negative power of X times a log factor. If there are O(log X) blocks (or any number whose product with the RHS tends to zero), the average of their sum E_q tends to zero. Markov shows that a 1-o(1) fraction of the primes simultaneously has max_i E_q(alpha_i)=o(1). Every pair-sum or pair-difference law, including between widely separated blocks, is then conditionally uniform in q given its actual residues modulo d, with TV=o(1), uniformly across all the chosen pairs. The modulus d may itself depend on the entire collection of rows before the prime is selected.

A stronger uniformity over d is available at the cost of a smaller range. Sum (3) over d<=D=X^eta, considering a prime dividing d as exempt for that d (the denominator for the average over all primes is only larger). This costs at most

    C (log Q)^(2/3) [D^(4/3)/Q^(1/3) + D^2 Q/X^(2/3)].

If 4eta<theta and 2eta+theta<2/3, even O(log X) rows admit a 1-o(1) fraction of primes simultaneously good for every d<=D coprime to q. The old modulus can now be chosen adaptively *after* the good prime is selected. No independence of the original single-vertex residues is asserted. Subsets or weightings of a block selected after q are not covered unless included in the predetermined family.

For d=1 the exponent 2/3 is sharp as a general upper endpoint: a uniform m-point set has pair-sum support at most m(m+1)/2 and pair-difference support at most m(m-1)+1. At q/m^2 tending to infinity either pair law has TV tending to one from uniform. At critical size m comparable to X^(1/3), (3) gives mixing up to X^(2/3) divided by sufficiently growing logarithmic factors, or any fixed exponent below 2/3. There is no corresponding single-vertex equidistribution claim in the region q much larger than m.

## Significance and limitation for the root

This removes a potential source of persistent modular concentration from arbitrary critical rows on most common prime radices, and provides a conditional version robust across a whole band of old and late scales. It is compatible with the large matching obstruction for the singleton quotient/remainder cuts: a sparse singleton law can have an almost uniform pair convolution. In particular, this makes a strategy relying on a uniform pair-law entropy deficit at typical prime moduli untenable. A successful argument using CRT concentration must select exceptional moduli or retain physical information about gap size; modular equidistribution alone does not force the short physical gaps needed in DiagonalFreeGapSpectrum.md and the stationary tangent approach. It neither proves unbounded cubic budgets nor constructs a counterexample.

## Regression and audit

Companion verify_prime_radix_conditional_mixing.js, commit 5d1e0846e4ddbfce67d6be18ad2474dd9117d827, executed in V8. Exact BigInt regression on 37 B3 rows, 443 configurations, 1853 prime instances, 12971 physical conditional discrepancy identities, 3706 Holder inequalities, 1853 mixed inequalities, 232507 circular rational separation checks and 886 weighted sampling inequalities. No floating-point Fourier evaluation is used. The analytic sampling estimate and asymptotic prime argument above are written proofs only.

Read latest STATE and 16 concurrent changes since 6d03fcd0, including recent cubic residue entropy and critical-host peak notes, plus existing Fourier restriction, prime matching, stationary tangents, marked recurrence, Sidon countermodel, residue-profile and rank-loss grafts. Broad comparison capped at 300 changed files (1935 commits), so novelty is relative to inspected inventory. Desk page and agent brief show the root open, zero active agents, existing checked finite density bound and two incomplete reductions; search of upstream PRs found reductions and pairwise variants, no exact root filing identified. No new desk lease.

Reconciled original depth15 local opening and four completed range receipts: 33608892 + 1420726015 + 1520066998 + 952479364 + 1508493540 = 5435374809 visits, covering all 38690 seeds with matching source and binary hashes; all five jobs in 47496292885 successful. Independent strict replay receipt 2884997469 visits, zero terminal rows. Pinned positive witness core/upstream receipt exit zero, no global numerical lower-bound kernel certification claimed. No repeated enumeration. New primitive-quartic receipt source 3f5f8b128044 validates PrimitiveQuarticMass, PrimitiveQuadDegree and PrimitiveQuadFibres, but overall all_passed=false; FiniteWindowDuality unused-simp and PairRowCharges unknown tactic were both repaired concurrently in current branch files. No fresh kernel verdict on those repairs; field workflow 47679360689 still queued. No root submission or reassignment.
