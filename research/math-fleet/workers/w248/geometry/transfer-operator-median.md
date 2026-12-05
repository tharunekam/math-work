# A transfer operator bounds all original signed quantiles and identifies the limit of the seed method

For every principal modulus, the first median, every fixed quantile in (0,1), and every mode of the original signed SL₂(ℤ/n) distance distribution have limiting upper coefficient **7.566** in units of log n. The signed diameter has upper coefficient **15.132**. Among the actual comparisons through the first median at least (0.82398−o(1)) rise strictly, and after the guaranteed first ⌊5.3374 log n⌋ ranks the remaining comparisons through that median rise with fraction at least 0.40243−o(1). The proof applies to composite, even and odd n as well as primes.

These improve the previous 7.6254 and 15.2508 constants by accounting for correlations of successive continued-fraction digits. An independent upper pressure bound establishes that **7.560 cannot be certified by optimizing the stationary digit law alone** with the same collision estimate and sparse expansion rate. This second assertion describes a limitation of this proof, not a lower bound of 7.560 on the actual median. The integral-volume lower coefficient for the actual median is still 3/log φ.

## Entropy, norm and the median objective

Write z=0.11661, which is a certified lower bound for the logarithmic signed ball growth while its density is at most 0.0001, by volume-profile/cusp-run-profile.md. For a supply of distinct canonical digit strings with entropy per marked cost h and a uniform typical-prefix norm upper rate μ, biased-continued-fraction-ball.md gives the following. If 2μ>(log φ)/2, h>z and 4μ>h, then the infimum of the limiting median upper coefficients supplied by this estimate is at most

    F(h,μ)=3/z + 3(z−h)/(z(4μ−h)).

Indeed at any c<3/(4μ−h), after arbitrarily small tolerances, the ball at ⌊c log n⌋ has at least n^(ch−o(1)) points. The sparse expansion reaches a fixed positive density in at most ((3−ch)/z+o(1))log n more steps. From there a bounded number reaches a median; fixed quantiles and all modes are at bounded distance from this median. Take c up to the endpoint. Diameter is at most twice the first radius whose ball has more than half of the group.

For any proposed C in the range treated below put m=1−Cz/3, A_C=4m/(1+m), B_C=z/(1+m). The inequality F(h,μ)<C is exactly

    h−A_C μ>B_C.

This formulation needs only a certified lower bound on an operator applied to one positive function. It avoids separately optimizing a high-dimensional probability table or assuming independent consecutive single digits.

## A finite block law from a positive operator

For A,B>0 take f_k(x)=1/(k+x) on [0,1] and define

    (Tg)(x)=Σ_k exp(−B(k+1))(k+x)^(−A) g(f_k(x)).

In the lower certificate use digits 1,…,96 and rational A=1.655211, B=0.0683566, both at least their C=7.566 objective values. There is an explicit positive, decreasing, continuous piecewise-linear g with g(0)=1 and

    Tg ≥ (1+0.000042937)g  on the entire interval.

Use b=100000 iterations starting at x=0. For the matrices C_k=[[k,1],[1,0]], the product of the successive multipliers k+x equals the top-left entry of the complete matrix product P. Its operator norm lies between this entry and twice it. Therefore the sum over all b-digit blocks of the weights exp(−B·cost(P))‖P‖^(−A) is at least 2^(−A)(1+0.000042937)^b>1; use Bernoulli's inequality and 2^A<4. This block sum Z is finite. Define a probability law on blocks by dividing those weights by Z. For its mean cost D put h=H(block)/D, μ=E log‖P‖/D. Directly from that definition

    h−Aμ = B + (log Z)/D > B.

Concatenate independent blocks of this law. Each digit string is a distinct positive integral endpoint (the block size is even); it has the registered alternating-run geodesic with cost differing from the digit cost by one. The strong law bounds all completed prefix norms, since log norm is subadditive. More explicitly, for any v>μ the excess log‖P‖−v·cost has strictly negative mean, so along typical independent blocks its running maximum is o(R) for total cost bounded by R. Unfinished blocks have bounded length because both block size and alphabet are fixed. The strong law for cost and minus log probability gives at least exp((h−ε)R) distinct retained endpoints of cost ≤R with every canonical prefix norm ≤exp(vℓ+εR), exactly the hypothesis of the congruence collision argument.

For these blocks h≤2μ. The typical endpoints above lie in an integral norm ball of height exp((μ+ε)R); the number of determinant-one matrices with entries bounded by H is O(H²). For a primitive first column of sup norm j there are O(j) choices and then O(1+H/j) choices for the second column by the unimodular affine line. Sum over j≤H. Take ε→0. Since B/(2−A)>0.19, the displayed positive pressure gives μ>B/(2−A)>0.19>(log φ)/4, also h>z and 4μ>h. Thus every hypothesis of the median bound holds. The signed rank fraction uses the already proved g_i≤6φ^I for I actual strict increases through the median and the positive-density median sphere. Its numerator is (3/log φ−o(1))log n. Division by the new radius bound gives the two proportions, subtracting the initial fully increasing interval for the second.

## An upper certificate for every stationary digit law with finite expected cost

Now use every digit k≥1. For rational A=1.6555300, B=0.0683471, both at most the C=7.560 objective values, a second positive bounded shape obeys

    Tg ≤ (1−0.000165282)g  on [0,1].

For any stationary law with finite mean marked cost, the continued-fraction state x is determined by the infinite past; every two inverse maps contract by at least a factor four. Let p_k be the conditional probability of the next digit given that past. The entropy rate per digit is the mean of −Σ p_k log p_k, which is finite since mean cost is finite. The elementary log-sum inequality bounds

    −Σp_k log p_k − AΣp_k log(k+x) − BΣp_k(k+1)
       + Σp_k log g(f_k(x)) − log g(x) ≤ log(1−0.000165282).

Indeed the unnormalized weights exp(−B(k+1))(k+x)^(−A)g(f_k(x))/g(x) have sum at most the displayed factor. Take expectations. Stationarity cancels the two bounded log-g terms; the expected logarithmic cocycle gives the exact norm rate per digit. The equality with the Lyapunov rate follows from the singular-value/top-left bound and summable two-step contraction starting the continued fraction at zero. After division by mean cost D this gives h−Aμ<B for the true entropy and norm rates. It also applies to finite-block laws by taking a stationary uniform random phase along the blocks. Since the certificate uses smaller weights' exponents A,B than the proposed objective, the same strict obstruction holds at the objective coefficients. Thus within this stationary entropy, determinant collision and fixed sparse expansion argument the optimum is bracketed between 7.560 and 7.566. No optimality for the actual distance distribution is assumed.

## Integer enclosure on the entire continued-fraction interval

verify-transfer-median.cjs includes both chosen shape tables on the 1/256 grid. They are rational input data; the checker proves positivity and monotonicity directly. Divide [0,1] into 32,768 cells. In a lower cell bound the decreasing weight at its right endpoint and the increasing factor g(f_k(x)) at its left; compare to g at the left. Reverse the choices for the upper certificate. Linear interpolation is rational with directed rounding, including at both endpoints of the domain.

At x=0 the integer atanh series from verify-biased-ball.cjs encloses log k. To bound exp(−u) from below and above use respectively (1−u/2³⁰)^(2³⁰) and (1+u/2³⁰)^(−2³⁰), with the appropriate bound on u and outward rounding of each of the thirty squarings on the 10²⁰ grid. At the forward grid step 1/J, m=kJ+j, use

    1−A/m+2/m²−3/m³ ≤ (1+1/m)^(−A) ≤ 1−A/m+3/m².

Taylor's theorem supplies alternating signs of the second, third and fourth derivatives; the checker validates the numerical coefficients by rational products. All weight updates and sums use integer numerators and denominators. The upper infinite tail k≥97 costs at most 16 times the first omitted weight times g(0), since 1/(1−exp(−B))≤(1+B)/B<16. The full finite certificate gives minimum relative lower margin 42,937 parts per billion, and upper margin 165,282 parts per billion. Both actual C-to-objective parameter directions are checked by integer cross multiplication.
