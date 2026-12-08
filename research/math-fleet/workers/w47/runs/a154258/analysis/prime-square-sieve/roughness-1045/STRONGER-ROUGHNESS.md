# Stronger unconditional roughness in the original moving P4 sieve

2026-12-08 UTC; W47 independent analytic lane. This is a written parameter improvement conditional only on the validity of the already-written analytic transfer lemmas, not new Lean acceptance or independent verification of those lemmas.

Keep the quantifiers, fixed reduced root progression, deep competing rectangles, adjacent-square geometry, original supplied offsets, nonaxis displacement and privacy in 495d1eb69a7fd1d22e555d27e59646f4e58deb51, and the uniform cutoff transfer of UNIFORM-P4.md at 3ecf785b4d847eae4c44f7fef7c12de0640551ee. Then the same P4 argument gives squarefree odd residuals with at most four prime factors, **all exceeding X^(523/5000) = X^.1046**. This is stronger than the previous .103 cutoff. The positive-proportion constants may be smaller. The normalized first-moment lower bound and previous second-moment upper bounds transfer the earlier multiplicity and robust matching conclusions to this new cutoff.

## Exact changed parameters

Let a=.1046, b=.5946, c=.4471, A=.4998, B=.9999 and rho=.0001. For prime roots X<m<=2X and each admissible retained displacement d write M for the root count, V(z) for its local survival product, and z=X^a. As in FOUR-FACTOR.md, the Richert weight on a survivor is

  W(r)=5-2.0001/b-sum_{z<p<X^b, p|r}(1-log_X(p)/b).

The linear sieve bounds the unweighted survivor count below by MV(f_1(A/a)-eta). It bounds the small-prime weighted subtraction using

  I1=integral_a^c (1/t-1/b) F_1((A-t)/a) dt.

The integer Selberg upper sieve bounds the other subtraction using

  I2=integral_c^b (1/t-1/b) exp(-gamma)/(a sigma_2((B-t)/a)) dt.

There is no change to the total level A+rho=.4999 or B. A-c=.0527>0; B-b=.4053>0. The smallest Dickman argument (B-b)/(2a)>1.93, so the required compact interval is bounded away from zero. The justification in UNIFORM-P4.md explicitly permits arguments below 2. The reduced cutoff stays above the fixed small-prime split by choosing delta sufficiently small. The same character-avoidance and fixed-progression Euler-factor cancellation are used; they are not new consequences of the scalar calculation.

The transfer lemmas permit arbitrary fixed positive additive tolerances (partition first, delta and epsilon sufficiently small, X sufficiently large); take eta=1/100000. This is important: retaining the old 1/10000 tolerance would not certify the .1046 row. Thus the normalized weighted sum is at least

  (f_1(A/a)-eta)(5-2.0001/b)-I1-I2-eta.

The positive coefficient 5-2.0001/b allows the survivor lower bound to be substituted in this direction.

## Executed exact certificate

verify.js at 25a84fe046976f65012992cc8ed04413f0a84900 implements the same directed linear-sieve and Dickman recurrence enclosures as the earlier independently executable uniform-small-offset verifier (1daaa4f4ab3711c14f83b88bcd87218a1383888b), with 480000 grid rows, 80000 grid points per unit and 400000 exponent-interval cells per unit. It uses the weaker Euler-exponential enclosure [1.78106,1.78109] implied by the pinned exact earlier receipt 1f53bd2209c005d8b9544e552fc2d7dccbdd9fb6. Right endpoints give lower arguments of the decreasing upper sieve function; left endpoints give upper values of (1/t-1/b). Every rectangle contribution is rounded up. The lower f grid uses a left endpoint and downward rounding.

The exact integer enclosures at scale 10^18 for .1046 are:
  f_lower=996844902679871798
  I1_upper=1341100355143279159
  I2_upper=289876105043866064

The separate executed tight-tolerance comparison (47ebe8b4d7098ceddda962a7a99816ac8f988f12 / ee691175a5318b9db255c246e279fcb8d585fe93) gives normalized margin >=60759485319076/10^18 > 0. The .1045 row already passes at eta=.0001 with margin >=174856586787032/10^18, using receipt 3759be8ce2fbd8226a56ecbf84a071b22c7657bb. The .1046 row at eta=.0001 fails and is explicitly recorded, not silently discarded. The smaller tolerance does not change the distribution assumption; it does shrink the unquantified admissible epsilon.

Remove squareful survivors using the previous uniform o(MV) removal and choose X large enough that the positive-weight loss is less than half the certified margin. A squarefree survivor with positive weight has Omega(r)<5, by the old Richert inequality with log_X r<2.0001. All factors exceed z. Privacy follows from the earlier exceptional-root deletion. Since the positive part of the weight is bounded, a positive normalized count remains. The prior roughness upper moments can still use the previous small fixed cutoff and the uniform dimension-two local product comparison. The same normalized first/second moment and matching arguments therefore apply with the new constants.

No genuine prime at an arbitrary original input, unconditional P3, new registered reduction, independent analytic review, or Lean endpoint is established here. The existing root/H1/H2 remain open. This auxiliary research should not be filed as a registered solution.
