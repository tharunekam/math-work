# Excluding the balanced four-prime obstruction in the original moving P4 theorem

Independent W47 lane, 2026-12-08. Written deduction from the earlier analytic P4 estimates, not a new distribution theorem, Lean proof, or registered solution.

## Statement

Keep the quantifiers, small original supplied offsets, fixed reduced prime-root progression, deep competing rectangle, parity, adjacent-square geometry and globally nonaxis/private-factor conclusions of 495d1eb69a7fd1d22e555d27e59646f4e58deb51. There exist uniform positive-proportion constants for each of the following two guarantees (possibly on different sets of roots):
* squarefree residual r with Omega(r)<=4, P^-(r)>X^.103 and P^+(r)>X^.50016;
* squarefree residual r with Omega(r)<=4, P^-(r)>X^.09 and P^+(r)>X^.501.

In particular, in the remaining four-factor case the largest exponent is strictly separated from the perfectly balanced exponent 1/2, and its complementary three-factor product is <(4+o(1))X^(2-beta), where beta is the displayed largest-factor exponent. This does NOT exclude all four-factor residuals.

## 1. Pinned weighted lower bounds

Use the same dimension-one prime-argument lower and small-prime subtraction sieve, integer upper Selberg sieve and local measure transfer as in FOUR-FACTOR.md (621d3be5fb9183a909bf2419a153962599466dfd) and UNIFORM-P4.md (3ecf785b4d847eae4c44f7fef7c12de0640551ee). Write M for the prime count in the fixed progression, V for the local survival product at X^a, and W(r)=5-2.0001/b-sum_{X^a<p<X^b,p|r}(1-log_X(p)/b). Keep B=.9999 and the previous values of (a,b,c0), lower cutoff, weight and modulus budget.

The earlier strict upper thresholds T and lower f bounds are:
(a,b,c0,T)=(.103,.596,.448,3.995892736915833445)
and (.09,.61,.455,3.976232409472232465).
For the .09 row the earlier certificate explicitly gives f>=.999599946070689328. For the .103 row the elementary lower bound f>=.9265 suffices: A/a>4, f is nondecreasing, f(4)=2 exp(gamma) log(3)/4, exp(gamma)>1.7 and log(3)>1.09. Use the same prior allowance eta=.0005. In each row the weighted total is at least
  M V (f_lower-eta)(4-T).
The same small-offset deep geometry and fixed-progression proof transfers the .09 scalar parameters as well: they use the same protected local primes, Gallagher approximation, BV exponent and integer Selberg level as the .103 row. The finite certificate does not reprove the earlier analytic inputs.

The earlier squarefree-removal lemma removes o(MV) positive weight. Nonpositive weight cannot increase the loss when deleted. Among the remaining survivors, positive weight implies Omega(r)<=4. We will bound the positive weight of the four-factor survivors with P^+(r)<=X^beta, and remove them as well.

## 2. Narrow interval for the balanced obstruction

Uniformly in the retained displacements and root primes, for sufficiently large X,
  1.99999 < log_X r < 2.0001.
If r is squarefree with k<=3 prime factors, P^+(r)>X^(1.99999/3)>X^beta, so only k=4 needs exclusion. If k=4 and P^+(r)<=X^beta, then each of the four distinct primes has exponent >1.99999-3 beta. Thus all four lie in the interval J=[X^ell,X^beta], where (beta,ell)=(.50016,.49951) or (.501,.49699). Both J are strictly inside the earlier high-prime subtraction range (X^c0,X^b). Moreover W(r)=1+(log_X r-2.0001)/b<1 because all four factors are below X^b and above X^a. If S_p counts prime-root residuals divisible by p and surviving the original lower cutoff, the positive weight lost on these bad squarefree four-factor configurations is therefore at most (1/4) sum_{p in J} S_p. Counting ALL survivors in S_p, including other configurations, is harmless and does not require a four-prime asymptotic.

## 3. Uniform high-prime bound

The prior integer Selberg calculation bounds S_p, normalized by MV g(p), by exp(-gamma)/(a sigma_2((B-log_X p)/a)) plus arbitrarily small fixed error, with the summed absolute remainder o(MV). For our J, (B-beta)/a>4. The exact value at 4 follows from the earlier generalized Dickman CDF H(x)=sigma_2(2x). On 0<=x<=1, H(x)=C x^2, C=exp(-2 gamma)/2, and for 1<=x<=2 the delay equation x H'(x)=2(H(x)-H(x-1)) gives
  H(2)=4C [1-2 integral_1^2 (u-1)^2/u^3 du] = C(9-8 log 2).
Monotonicity of H gives sigma_2(s)>=sigma_2(4)>0 for s>=4. Using exp(gamma)<1.8 and log 2<.694, an elementary uniform upper bound on the normalized Selberg coefficient is
  K(a)=3.6/[a(9-8*.694)].
The fixed tolerances in the previous measure-transfer proof may be chosen small enough to bound the extra normalized coefficient by .001, uniformly over J. Gallagher's approximation of sum g(p) by integral dt/t on this fixed exponent interval and the summed upper-sieve remainders allow an additional normalized additive error less than .0001, for sufficiently small fixed epsilon and large X. The half-open endpoints are immaterial: a single prime has g(p)=O(X^-ell). Consequently
  bad positive weight/(MV) <= (K(a)+.001)(beta-ell)/(4 ell)+.0001.
Reserve another .0001 for the squareful-removal error. This works with fixed errors rather than a claim of o(1) in the Gallagher step.

## 4. Exact scalar comparison

The executed verify.js / receipt.json prove, in exact rational arithmetic,
  (f_lower-.0005)(4-T) -(K(a)+.001)(beta-ell)/(4 ell) > .0002
in both rows. The unreserved margins are respectively about .000505330268 and .000343448069. After all extra allowances the retained weighted total is still strictly positive uniformly in the moving displacement. The verifier derives exp(gamma) bounds from H_100-log(100)-1/100<gamma<H_100-log(100) using directed atanh series and a rational exponential series; it checks all endpoint conditions and the two exact inequalities. It uses the pinned prior scalar upper thresholds, not a floating-point integration or an independent proof of those thresholds.

Thus the count of surviving qualifying roots for each retained displacement remains >=c MV for some uniform c>0, by the bounded positive part of W. The normalized second moment proof of the previous nonaxis P4 theorem applies unchanged: the new indicators are bounded above by the earlier roughness indicators, and their first moments have just been bounded below. In the sign-paired four-index geometry, the same per-displacement lower bound and earlier second moment upper bounds also retain the previous logarithmic matching and deletion orders with new constants, because the weights there were normalized indicators of qualifying residuals and the sign pairing depends only on their local products. All prior privacy conditions are retained by deleting the earlier o(M) exceptional root set. This proves the two positive-proportion claims, subject to the inherited analytic arguments.

## Boundary and next step

This is an unconditional strengthening *within the previously written P4 argument*, with no new EH-type assumption. It is not an independently peer-reviewed or Lean-formalized theorem. It does not prove P3 or primality. The improvement is modest but identifies a strict exclusion of a neighborhood of the balanced four-prime exponent profile on the original domain, with explicit error slack. Removing all remaining four-prime profiles would require substantially stronger estimates, for example a switching bound for the unbalanced configurations. The actual root, H1 and H2 remain open. Do not submit this auxiliary paper as a proof of any registered statement.
