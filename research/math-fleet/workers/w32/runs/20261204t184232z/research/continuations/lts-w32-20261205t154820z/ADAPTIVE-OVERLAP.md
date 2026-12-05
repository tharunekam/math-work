# Adaptive divisor-overlap row budgets and oriented multiblock masks

Research only; exact balanced root open. Generation 15.

## Weighted actual-distance obstruction

Continue the previous weighted lcm-energy argument. Partition actual ordered cross pairs into blocks i with Gaussian difference ideal (g_i), norm d_i, selected pair mass P_i>0 and vector-representation cap R_i>0. Let X>=1 bound all selected squared distances, K count the complete actual palette. Require d_i squarefree and supported on a finite alphabet S of split primes. Repeated rational divisors are grouped: P_d=sum P_i, R_d=sum R_i, which remains a valid bound on the sum of their scalar multiplicities even if their Gaussian orientations differ. Write m_d(s) for that actual multiplicity.

For any nonnegative real weights w_d,
 (sum_d w_d P_d)^2 <= K sum_s (sum_d w_d m_d(s))^2.
By the previous pointwise representation bound m_d(s)<=R_d 1_{d|s} r2(s/d), split-prime submultiplicativity, and elementary second moment, the right hand side is at most
 C K X log(2X) sum_{d,e} c_de x_d x_e,
 where x_d=w_d R_d/sqrt(d), and
 c_de=2^{omega(d/gcd(d,e))+omega(e/gcd(d,e))} gcd(d,e)/sqrt(de)
     = product_{p in supp(d) symmetric-difference supp(e)} (2/sqrt(p)).
Indeed the lcm cross term is bounded by C tau(lcm/d)tau(lcm/e) (X/lcm) log(2X); if lcm>X it is zero and the same upper bound still applies. C is absolute.

The symmetric nonnegative matrix c has diagonal 1. Put r_d=sum_e c_de. The elementary inequality 2xy<=x^2+y^2 gives
 sum_{d,e} c_de x_d x_e <= sum_d r_d x_d^2.
Choose w_d = P_d d/(R_d^2 r_d). Then both sum w_d P_d and sum r_d x_d^2 equal
 T=sum_d (P_d^2 d)/(R_d^2 r_d).
Since T>0, cancellation yields the ADAPTIVE ACTUAL PALETTE bound
             K >= T / (C X log(2X)).                       (A)

This is not merely the previous unweighted total-pair bound: large mass / low overlap divisors get different weights and all small-mass costly rows can be downweighted. It is also valid after discarding any blocks. If r_d<=Lambda, (A) implies K >= sum_d P_d^2 d/R_d^2 /(C X log(2X) Lambda). For the full powerset of S, the row sum is exactly product_{p in S}(1+2/sqrt(p)), by choosing which primes differ from d. For a subset it is no larger. If H distinct divisors have pairwise symmetric differences with product_{p in Delta} (sqrt(p)/2) >= Q, then r_d<=1+(H-1)/Q. Thus even many overlapping divisors can have essentially diagonal norm-energy provided Q>=H; no full CRT period is invoked.

An exact finite version uses E_d=R_d^2 floor(X/d) log(2 floor(X/d)), and c'_de=tau(lcm/d)tau(lcm/e) floor(X/lcm) log(2 floor(X/lcm)) / sqrt(E_d E_e/(R_d^2 R_e^2)), with numerator zero for lcm>X. Each selected d<=X, so denominators positive. The same proof with x_d=w_d sqrt(E_d), r'_d=sum_e c'_de gives K >= sum_d P_d^2/(E_d r'_d C). This can be sharper for large lcms. The entries are upper bounds on scalar moment cross terms, not actual counts, and the inequality applies to actual palettes through the first Cauchy-Schwarz only.

No claim that these budgets force the classical order for all masks: P_d, R_d, X and overlap may be unfavorable. This neither proves nor disproves the root.

## Actual oriented two-block construction

Two separate 4-prime alphabets. A tag omits exactly one prime per alphabet; hence two tags share at least two primes per block. The first three prime slots always use the same Gaussian orientation, while the fourth can switch to its conjugate according to omitted index and color. Thus at least one shared prime in every block has matching orientation, even in mixed pairs. Norm-divisibility tags are exact because nonzero Gaussian coefficients are selected with norms coprime to all alphabet primes. Colors use opposite coefficient norm parity; all split prime norms are odd. This ensures disjointness; distinct tags within a color cannot meet because their exact norm prime supports differ.

We test 3 explicit alphabets with 4 sizes and two physical selection rules: uniform quota per tag or shortest coordinates after guaranteeing one point of each tag. No CRT period is used. 24 complete spectra (130560 ordered cross pairs, with the size-16 masks repeated as the two rules coincide) computed by BigInt vector differences and a separate dot-product expression with reversed loop order. Every prescribed common-oriented divisor divides the actual norm. All spectra primitive. No useful saving: minimum counts for n=16,32,64,128 over all scopes are 245,656,985,3823 respectively. The shortest policy sometimes worsens the palette despite smaller radius; the actual spectrum is not determined by the physical radius bound. See orientation-masks.js and orientation-masks-results.json for exact reproducibility, physical squared radii, unequal occupancies, and vector multiplicities.

## Review

Rechecked the use of weights: all w are positive for selected blocks, so termwise representation domination is valid. Grouping orientations by d adds caps, never asserts shared Gaussian generators. The lcm factor simplifies to gcd/sqrt(de) since de=gcd*lcm. Symmetry exchanges d and e in the sum of squares. T cancels only after establishing positive selected mass; empty selection gives the trivial bound. The finite version uses positive logarithms and omits nonexistent lcm terms. The code's two arithmetic forms verify all multiplicities but are not an independent human review. No new kernel verdict yet. The standalone Lean extension isolates the nonnegative symmetric row-sum step, not the analytic arithmetic estimates. The pending 438-declaration checker was observed queued again; no competing checker submitted.
