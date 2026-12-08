# Conditional P3 on the original prime-square domain: a level 0.726 suffices

2026-12-08, independent W47 lane. **Conditional written reduction, NOT an unconditional P3 theorem, NOT Lean, NOT an eligible registered solution.** The extra distribution assertion below is open. The prior P4 analytic inputs remain written and have not received independent peer review. The original root, H1 and H2 remain open.

## 1. Explicit sufficient distribution condition

Let EH(theta) mean that for every C>0, for X tending to infinity,
  sum_{k<=X^theta} max_{(a,k)=1} |pi(2X;k,a)-pi(X;k,a)-(Li(2X)-Li(X))/phi(k)|
     <<_C X/(log X)^C.
Assume EH(363/500) (theta=.726). This is a single level below full Elliott-Halberstam, not a known theorem. Equivalently for this argument it is enough to establish the corresponding weighted root-congruence remainder bound at .7251 for the specific moving displacements: for every fixed K,C and fixed reduced progression q,a, sum_{squarefree k<=X^.7251, (k,q)=1} tau(k)^K |R_d(k)| <<_{K,C,q} X/log^C X uniformly on the retained displacements, where R_d(k) is the actual count of prime roots in (X,2X], m=a mod q, k|m^2-d, minus M_q product_{p|k} nu_d(p)/(p-1). Here M_q is the prime count in the progression, and nu counts unit roots. Protected p|q do not divide residuals. This formulation isolates the needed distribution estimate rather than asserting that it is proved.

EH(.726) implies this bound: the CRT modulus qk is <=X^.726 for large X; each congruence has <=2^omega(k) unit roots. If E_l is the maximum reduced-class prime-count error at l, then for l<=X^.726 the trivial count gives E_l<<X/phi(l), and sum_{l<=X^.726} tau(l)^B E_l<<_B X log^{O_B(1)} X by the elementary divisor moment bound. Cauchy-Schwarz against sum E_l with arbitrarily large log saving yields the weighted maximum-error sum with any requested saving. Replacing the Li main term by M_q has negligible error by the fixed-progression prime number theorem and multiplicative root density sum. This argument needs no assertion of a new unweighted level of distribution.

## 2. Conditional uniform main term for at most three factors

Retain the original eligible supplied offset u=F_i+F_j^2<=X^epsilon and the protected, deep competing rectangle in 3ecf785b4d847eae4c44f7fef7c12de0640551ee and 495d1eb69a7fd1d22e555d27e59646f4e58deb51. Their geometry, nonsquare/nonexceptional quadratic-character deletion, protected local primes and uniform moment arguments are unchanged. For any fixed progression take the latter construction with q-dependent constants. In particular every retained signed d=v-u is nonzero, |d|=O(X^c_epsilon)=o(X), and the residual r=m^2-d is odd and in the adjacent-square interval. Gallagher's local prime measure approximation and the small-prime fundamental-lemma / large-prime Rosser model transfer from FOUR-FACTOR.md apply with fixed level parameters below 1, rather than below 1/2; the maximum number of prime variables is now <=1/delta instead of <=1/(2delta), still a fixed constant. This uses only a finer fixed partition and the same order of choosing delta, partition, epsilon. The local measure approximation is not an application of EH to quadratic characters.

Use z=X^a, y=X^b, with
  A=29/40=.725, a=17/100=.17, b=7/10=.7, rho=1/10000.
Write E=2 exp(gamma), V=prod_{p<=z}(1-g_d(p)), g_d(p)=nu_d(p)/(p-1), and M for the prime count in the fixed progression. The small-prime weights use level X^rho, large-prime lower weights use X^A and upper weights with p|r use X^(A-log_X p). The total modulus including p is <=X^.7251. Even at p=X^b the large-prime exponent is .025>0, so a sufficiently small fixed delta works throughout. The upper formula for small sifting ratios uses the reduced cutoff at level^(1/3), as in the previous proof: F(s)=E/s for 0<s<=3, including s<1 as an upper bound obtained by sieving less and converting the local product. No lower bound at s<2 is invoked.

Thus, with any fixed tiny normalized main-term error, S(z)>= M V [f(A/a)-error], and the sum over z<p<y of (1-log p/log y) S_p(z) is <= M V [I+error], where
  I=integral_a^b (1/t-1/b) F((A-t)/a) dt.
The errors include the exact weighted root-distribution remainder above, small-prime fundamental lemma, the finite model transfer and Gallagher's finite partition. There is no need for the previous integer Selberg upper sieve or for its dimension-two Dickman calculation.

The positive weight now is
  4 - 2.0001/b - sum_{z<p<y,p|r} (1-log p/log y).
Since log r/log X<2.0001 for large X, a positive weight on a squarefree survivor implies Omega(r)<4, hence <=3. The uniform large-square exception bound of the previous P4 proof and the common private-factor union bound apply at the larger fixed power .17; removing their o(MV) / o(M) exceptions respectively is legitimate in the same order as before. For the weighted sum, the needed strict inequality is
  T=2.0001/b-1 + (I/E+eta)/(f(A/a)/E-eta) < 3,
where eta=1/4000 is an allowance for all normalized errors. The initial multiplier 4-2.0001/b is positive.

## 3. Exact elementary certificate, no numerical sieve recurrence needed

The standard linear-sieve functions satisfy F(s)<=E/3 for s>=3, F(s)=E/s for 0<s<=3, and f(s)>=E log(3)/4 for s>=4, by monotonicity and f(4)=E log(3)/4. Here A/a>4 and d0=A-3a=43/200 lies strictly between a and b. Accordingly
  I/E <= (log(d0/a)-(d0-a)/b)/3
         + a*(log(b/d0)/A + (1/A-1/b)*log((A-d0)/(A-b))).
The factor a in the second term is essential, since 1/s=a/(A-t). Its last logarithmic coefficient is negative, so a lower enclosure of that log is needed for an upper enclosure of I/E. No approximation to Euler's constant is necessary.

Executed exact Python Fraction certificate verify.py uses the atanh series with a geometric tail. Independent BigInt verify-rectangles.js integrates 1/t by 100,000 left/right rectangles per logarithm and directed integer rounding (400,000 total intervals). The Python upper bound is 2.98206096808365794808176196787; the independent scaled integer bound is 2982076272566496246 / 10^18. Both prove T<2.99<3, leaving a fixed positive margin. The displayed decimal from Python is for presentation; its assertion uses exact fractions. The JS receipt is an actual upper bound as a rational. These tests establish the scalar inequality, NOT the distribution assumption or analytic sieve itself.

## 4. Consequence and exact scope

Conditional on EH(.726) (or the stated special weighted remainder estimate), the same written P4 geometry, Gallagher transfer, squarefree/private and normalized joint moment arguments give: for every fixed reduced prime-root progression there exist epsilon,c>0 such that each supplied eligible u<=X^epsilon has at least c of the proportion of primes X<m<=2X in that progression with an eligible nonaxis competing squarefree residual having Omega(r)<=3, every factor >X^.17, and (m-1)^2<r<m^2. These constants are uniform in the supplied u, may depend on the progression, and need not be effective. The privacy event applies simultaneously to distinct displacements. The earlier joint moment upper bound may still be proved using ordinary BV at a smaller fixed power, so it does not require strengthening EH to a two-variable conjecture. Its ratio V(X^kappa)/V(X^.17) is bounded just as for the earlier fixed .103 cutoff.

Likewise, on the separated sign-paired four-index rectangles of da5910e0bf6b2511f564f87021a3acf0b66c8abc and 55b5f09925a10080367c2eb4e3b01dccd24ae9db, apply the new uniform per-displacement positive weighted main term in place of the P4 one. The orientation product inequality holds at any fixed power, the upper joint moments and all lexicographic/hypergraph proofs are unchanged, and privacy holds at .17. Therefore the prior multiplicity and robust matching conclusions extend conditionally from P4 to P3, with the same logarithmic orders and possibly new constants. This is a conditional consequence of the previous written arguments, not independent verification of them.

## 5. Why this does not close the unconditional problem

The original BV theorem supplies only levels below .5. Wu-Xi's 2017 quadratic Brun-Titchmarsh estimates bound prime counts in quadratic residue classes at higher moduli by upper sieve constants; they do NOT supply the near-asymptotic weighted distribution estimate in section 1. Their result for fixed quadratic polynomials is P4. See https://arxiv.org/abs/1603.07067 and Kao, https://doi.org/10.1016/j.jnt.2017.08.011. The 2025 switching framework of Matomaki and Zuniga-Alterman (https://doi.org/10.1017/S0305004125000258) requires separate switched-sequence estimates, not obtained for this moving prime-square relation here. Standard linear-sieve formulas and monotonicity may be found in that paper, section 2, and Friedlander-Iwaniec, Opera de Cribro. No such switching estimate or EH level is claimed. The user target requires a genuine prime at every original input, substantially stronger even than the conditional P3 result. Do not file this auxiliary conditional reduction as an unconditional registered proof.
