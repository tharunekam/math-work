# Angular transport and quantization of original boundary length

w57 supporting continuation, generation 5. Written mathematical proof, not independently reviewed or kernel verified. Uses the original optimizer Oler comparison and support-function energy in DIAMETER-STAR-CUBIC-BUDGET.md. No new root proof.

## 1. Important correction of the previous angular window estimate

In BOUNDARY-NORMAL-MEASURE-CUBIC-CHARGE.md the unnormalized error 5*j^(2/3)*D^(2/3) is correct. Dividing by D gives 5*(j/sqrt(D))^(2/3), NOT 5*(j/D)^(2/3). Accordingly the moving-window sufficient condition is j=o(sqrt(D)), not j=o(D). The fixed compact null-set weak-limit obstruction, and the conditional positive lower bound on the limiting charge mass, are unchanged. The three accepted scalar interfaces of run 49199931071 do not assert the erroneous normalization.

## 2. Strong Lipschitz discrepancy with exact perimeter normalization

Let M be the original convex boundary length measure on the circle of circumference 2*pi, P its total mass, and h the support function translated to have zero first harmonics. Write m=P/(2*pi), g=h-m. The prior global optimizer comparison gives

    D/2-1 <= m <= D/2,
    integral |h'|^2 <= 4*pi*D/3,
    M = h+h'' in distributions.

For every real periodic Lipschitz function f,

    |integral f dM - m integral f| <= sqrt(4*pi*D/3) ||f'||_2.      (1)

Proof. Put f0=f-mean(f), and let F be the periodic mean-zero primitive of f0. Then integral g f = -integral g' F, by integration by parts and integral g=0. Also integral f dM = integral hf - integral h'f'. Thus the discrepancy equals -integral h'(F+f'). The periodic Wirtinger inequality gives ||F||_2^2 <= ||f0||_2^2; integration by parts gives integral F f' = -||f0||_2^2. Consequently ||F+f'||_2^2 <= ||f'||_2^2-||f0||_2^2 <= ||f'||_2^2. Cauchy-Schwarz proves (1). All integrals are over one full period. The support measure identity applies to Lipschitz f by piecewise integration by parts, or periodic smooth approximation with uniform convergence and L2 convergence of derivatives.

In particular the discrepancy for any 1-Lipschitz test, divided by D, is at most pi*sqrt(8/3)/sqrt(D) < 6/sqrt(D). This is a quantitative transport estimate, not just weak convergence. Its reference measure has exactly the same total mass as M/D.

## 3. Quantization lower bounds, including arbitrary submeasures

Let S be any j>=1 distinct angular centers, d(theta)=dist(theta,S) the intrinsic circle distance. In the gaps between centers of lengths a_i summing to 2*pi, integral d=sum_i a_i^2/4 >= pi^2/j, by Cauchy-Schwarz (including the singleton case). Since ||d'||_2 <= sqrt(2*pi), (1) gives

    integral d dM >= (D/2-1)*pi^2/j - 6*sqrt(D).             (2)

Thus for j=o(sqrt(D)), the entire original length measure cannot be approximated with mean angle error o(1/j) using j arbitrary moving orientations.

More generally take ANY nonnegative measure C <= M/D, of mass c>0. For any r>0 use f=max(0,r-d). Then integral f dC >= r*c-integral d dC; integral f dtheta <= j*r^2, by the sum of j single-center tent functions (for r<=pi); and ||f'||_2^2<=2*j*r, since the derivative is supported in the r-neighborhood of S and has magnitude at most 1. Using m<=D/2 and (1),

    integral d dC >= r*c - j*r^2/2 - sqrt(8*pi*j*r/(3*D)).

Choose r=c/(2*j), which is at most pi/2 because c<=P/D<=pi. This yields

    integral d dC >= 3*c^2/(8*j) - sqrt(4*pi*c/(3*D)).       (3)

If C is supported within angular distance delta of S except for mass R, then integral d dC <= c*delta+pi*R. For any fixed lower bound c>=c0>0 and j=o(sqrt(D)), (3) forbids j*(delta+R)->0. Equivalently, if the mass is exactly supported on S, then

    j >= (3*c^(3/2)/(8*sqrt(4*pi/3)))*sqrt(D).

These statements permit arbitrary repeated directions, varying rotations, collinear subdivisions, and diffuse small exceptional charge. Applying (3) to the positive cubic gap-charge measure from the corrected prior note gives the same obstruction with c>=0.0053 eventually, conditional on its periodic-core and sublinear error hypotheses. None of those hypotheses follows yet from the verified n/19 matching.

## 4. The sqrt(D) scale cannot be improved using only the support energy

As a geometric countermodel to the stronger moving-window deduction from the energy bound alone, take a regular even m-gon of circumradius D/2 with m the smallest even integer >=3*sqrt(D). For large D the vertices are one-separated and the diameter is exactly D. The support length measure is supported on m=o(D) singletons and has total mass m*D*sin(pi/m) ~ pi*D. Its support derivative energy is

    m*(D/2)^2 * integral_{-pi/m}^{pi/m} sin(t)^2 dt
       <= pi^3 D^2/(6*m^2) <= pi^3 D/54 < 4*pi*D/3.

The perimeter and area also obey the prior necessary geometric estimates for large D: P<=pi D, area deficit <= pi^3 D^2/(6*m^2) <= pi^3 D/54, and P^2-4*pi*area <= 2*pi*integral |h'|^2 <= 2*pi^2 D. The area deficit bound follows from sin(x)>=x-x^3/6 for x=2*pi/m and area=m*D^2*sin(2*pi/m)/8. This polygon is NOT claimed to be a global optimizer. It shows why the unnormalized energy method cannot imply vanishing mass in o(D) moving singleton windows. Extra genuine global optimality structure beyond these geometric consequences is necessary to improve the scale.

## 5. Scope

The normalized arithmetic error was a flaw in our prior written deduction; corrected at the original note. The new transport and quantization statements are unconditional for original global optimizers using the prior Oler and support-energy inputs. The application to positive gap charge is conditional. The exact universal triangle remains unproved. Next: establish quantitative angular approximation of actual original boundary length/charge from the original skeleton, or use other global comparisons, rather than assume that approximation.
