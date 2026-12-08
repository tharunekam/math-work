# Lower conditional distribution levels for the original P3 construction

2026-12-08, independent W47 lane. This is a conditional improvement to the explicit EH(.726) reduction at 605d1c225ed09f9e2ebf032042ffbbcd710f5838. Neither improved distribution input is established. The unconditional prime-square P4 result remains as before except for the separately proved balanced-profile exclusion. No registered Lean theorem is proved here.

## The two parameter choices

With precisely the same original moving Fibonacci domain, nonaxis geometry, fixed reduced prime-root progression, private squarefree factors, and uniform per-offset positive-proportion quantifiers as CONDITIONAL-P3.md, either of these implications holds:
* EH(.714), or the same specified weighted moving quadratic-root remainder bound at .7131, suffices for P3 with P^-(r)>X^.15.
* EH(.719), or the corresponding weighted root remainder bound at .7181, suffices for P3 with P^-(r)>X^.17.

The second strictly weakens the earlier EH(.726) assumption while retaining the same .17 roughness. The first gives a further tradeoff in the distribution requirement. These assumptions are not claimed to follow from currently known distribution theorems.

Use A=.713,a=.15,b=.698 for the first row and A=.718,a=.17,b=.697 for the second. As before z=X^a, y=X^b and the small-prime modulus reserve is X^.0001. All moduli in the prime-argument lower and upper weights, including the condition p|r, are at most X^(A+.0001) and the fixed progression modulus can be absorbed in the strict gap to the respective EH levels. The prior finite partition and vector-sieve transfer applies because A-b is a fixed positive constant. The earlier weighted-remainder condition is sufficient by the same proof, with its exponent replaced as displayed.

## Sharper elementary sieve bounds

Write E=2 exp(gamma), Fbar=F_1/E and fbar=f_1/E. The classical linear-sieve equations give Fbar(s)=1/s for 0<s<=3 (the small-ratio upper bound also follows by the reduced-cutoff argument of the original proof), fbar(s)=log(s-1)/s for 2<=s<=4, and for s>3, (s Fbar(s))'=fbar(s-1); for s>4, (s fbar(s))'=Fbar(s-1). Since fbar is nonnegative, s Fbar(s)>=1 on s>=3. Integrating the lower equation from 4 gives fbar(s)>=log(s-1)/s for 4<=s<=5. Both lower-sieve arguments A/a are in this interval.

For 3<=s<=5, the upper equation and log(t-2)<=t-3 give
  s Fbar(s) = 1+ integral_3^s log(t-2)/(t-1) dt
            <= 1+(s-3)^2/4,
because t-1>=2. By monotonicity Fbar(s)<=1/3 as well. Consequently
  Fbar(s)<=min(1/3,[1+(s-3)^2/4]/s)  for 3<=s<=5.
All upper-sieve arguments above 3 in these parameter choices are below 5. No approximate evaluation of Euler's constant is needed.

## Exact upper integration

Retain the original P3 Richert weight and error allowance eta=1/4000. It suffices that
 T=2.0001/b-1+(Ibar+eta)/(fbar(A/a)-eta)<3,
 Ibar=integral_a^b (1/t-1/b) Fbar((A-t)/a) dt.
On each cell [l,r] the first factor is nonnegative and decreasing, and the actual second factor is nonnegative and increasing by the monotonicity of Fbar. An upper integral cell is therefore (r-l)(1/l-1/b) times the elementary Fbar upper bound at (A-r)/a. This justification does not require the upper majorant itself to be monotone. The exact verifier uses 20,000 cells per row, upward rounding each cell at scale 10^22, and a 100-term positive atanh-series lower bound for log(A/a-1). It proves respectively
  T <= 2.993998851708690985 < 2.995 < 3,
  T <= 2.993947469277462393 < 2.995 < 3.
The finite inequalities are executed and archived in verify.js and receipt.json. The strict margin permits the same order of choosing the small-prime split, fixed partition, and sufficiently small epsilon as in the previous P3 proof. There is no new distribution input or numerical approximation assumed in this scalar step.

All the earlier squarefree/privacy removal and normalized moment arguments carry over unchanged. Thus these estimates prove the two stated implications, including the earlier conditional robust matching conclusions, but do not establish their distribution premises. Neither the numerical certificate nor the implications establish unconditional P3, genuine primality, pointwise existence, or registered Lean acceptance. In particular current quadratic Brun-Titchmarsh upper bounds do not imply the weighted near-asymptotic root distribution needed here (Wu-Xi, arXiv:1603.07067; Kao, DOI 10.1016/j.jnt.2017.08.011). Root/H1/H2 remain open.
