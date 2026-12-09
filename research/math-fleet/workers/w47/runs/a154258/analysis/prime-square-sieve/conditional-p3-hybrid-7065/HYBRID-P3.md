# Hybrid conditional P3: three smaller sufficient levels and a restricted remainder support

W47 independent analytic lane, 2026-12-09 UTC. This is a written conditional implication and an exact scalar certificate, not a new distribution theorem, an independent proof of all inherited analytic estimates, a Lean proof, or a registered solution. The original root, H1 and H2 remain open.

Retain the domain, fixed reduced prime-root progression, deep competing Fibonacci rectangles, exceptional-character deletion, uniformity in the small supplied offset, squarefreeness, nonaxis geometry and privacy of the previous fixed-progression result (495d1eb69a7fd1d22e555d27e59646f4e58deb51). Retain the prior conditional P3 statement and EH definition in 605d1c225ed09f9e2ebf032042ffbbcd710f5838. The most recent all-prime-argument conditional calculation is 9b1ed13cc990ceef5ce81c45e62eee9a65c9bf75. Instead of using prime-argument upper weights throughout, switch to the original unconditional integer Selberg majorant for the top part of the Richert sum. This lowers the sufficient distribution levels without changing the P3 conclusion at any of the three displayed roughness exponents.

| sufficient EH(theta) | A | a | b | c | normalized margin lower bound |
|---|---|---|---|---|---|
| .7065 | .7063 | .138 | .7031 | .6807 | .001571943508081018 |
| .7085 | .7083 | .150 | .6980 | .6831 | .001416791890762031 |
| .7170 | .7168 | .170 | .6960 | .6933 | .002928841094545636 |

The previous corresponding sufficient levels were .708, .711 and .719 (see the earlier .17 row in b5b07fa1c7d04d543e274fe09a908c1da028ac48). All three conclusions require an unproved distribution input.

## 1. Restricted support for the extra distribution hypothesis

Write z=X^a, M for the prime count in the fixed progression q,b0, g_d(p)=nu_d(p)/(p-1) for p not dividing q, and V(z)=prod_{p<=z}(1-g_d(p)), omitting p|q. The exact remainder R_d(k) is the prime-root count in the progression with k|m^2-d minus M g_d(k), as in the earlier P3 note. Here it is sufficient to bound sum tau(k)^K |R_d(k)| << X/log^C X, for every fixed K,C, uniformly on the same retained displacements, over only the squarefree k coprime to q with

* k<=X^(A+.0001);
* at most one prime factor >X^a;
* no prime factor >X^c.

The small-prime weights have support <=X^.0001 and all their primes <=z. The large-prime Rosser weights also have all their primes <=z. Their supports are disjoint in primes. In the lower survivor term, the combined support has no prime >z. In the weighted subtraction for p in (z,X^c], the marked prime p is the unique factor >z, with support bound p*X^(A-log_X p)*X^.0001 = X^(A+.0001). At most omega(k) choices of p can contribute for a fixed k (in fact at most one on this restricted support). Thus the weighted remainder bound need not cover moduli containing two primes >X^a or any prime >X^c. There is no need to claim that this restricted estimate is equivalent to EH, or that known smooth-modulus distribution results prove it. It is sufficient for this proof and follows from EH(theta) by the earlier CRT, weighted Cauchy-Schwarz and trivial error bound, since theta>A+.0001. The fixed q can be absorbed in the strict exponent gap. Higher prime subtraction has no such distribution requirement.

## 2. Hybrid scalar argument

Use the prime-argument lower sieve at A and upper sieve for the marked primes through c, with the existing small-prime reserve and local measure model transfer as extended to levels below one in the earlier conditional P3 paper. The conditional distribution input is needed only for these terms.

For the remaining marked primes X^c<p<=X^b, use the integer Selberg argument in FOUR-FACTOR.md (621d3be5fb9183a909bf2419a153962599466dfd) and its fixed-progression extension (495d1eb69a7fd1d22e555d27e59646f4e58deb51), with B=.9999. This argument sieves integers m rather than assuming a high prime-distribution level: the size of the Selberg support squared is X^B/p and its summed endpoint errors are negligible. The Mertens normalization is exp(-gamma)/a, including the cancellation of the fixed progression Euler factors. All large-prime measure approximations, the normalized CDF transfer for the Selberg denominator, and the low-power upper second moment are inherited, with their order of choosing the small fixed cutoffs and epsilon unchanged. The minimum A-c is .0235 and B-b is >.296; all needed positive level ratios are bounded away from zero. No new uniform dimension-one hypothesis on the protected small primes is asserted.

The two normalized upper integrals are
  I1 = integral_a^c (1/t-1/b) F_1((A-t)/a) dt,
  I2 = integral_c^b (1/t-1/b) exp(-gamma)/(a sigma_2((B-t)/a)) dt.
The linear-sieve lower survivor factor is f_1(A/a). The weight on a survivor is 4-2.0001/b minus the sum of (1-log_X(p)/b) over distinct marked prime factors z<p<X^b. It has positive total normalized main term provided
  (f_1(A/a)-eta)(4-2.0001/b) - I1 - I2 - eta > 0.
Take eta=1/100000, allowed by the inherited fixed-error model transfer. The initial multiplier is positive in each row. For squarefree residuals log_X r<2.0001, positive weight gives Omega(r)<4: each factor below y=X^b contributes its log_X(p)/b plus 1-log_X(p)/b=1, and each above y contributes at least 1 to log_X r/b. Factors at y contribute 1 from the log term. Remove squareful survivors using the earlier o(MV(z)) estimate and shared-prime exceptions using the previous o(M) union bound. The positive normalized count per displacement remains after the bounded positive-weight loss. The inherited uniform second moments (ordinary BV at a sufficiently small fixed power) convert this to positive root proportions and the preceding sign-paired robust-matching conclusions, with possibly different constants. No stronger hypothesis on two-polynomial prime distribution is needed.

## 3. Exact directed arithmetic

verify.js (5cca1f426884c9e957e348527b6f29e9f1dec61c) uses the earlier integer recurrence enclosures for F_1, f_1 and the dimension-two sifting CDF, with 720000 mesh points and scale 10^18. In the dimension-two recurrence set H(s)=8 exp(2 gamma) sigma_2(s); H(s)=s^2 for s<=2 and (H(s)/s^2)'=-2 H(s-2)/s^3 for s>2. Monotonicity of H gives outward interval bounds after exact integration of 2/s^3 on every grid cell; the upper integrand for the high range is then 8 exp(gamma)/(a H(s)). The Euler exponential enclosure [1.78106,1.78109] is inherited from the exact earlier receipt 1f53bd2209c005d8b9544e552fc2d7dccbdd9fb6. F_1 is decreasing and f_1 increasing; left/right enclosures of their delayed terms bound the recurrences as in 25a84fe046976f65012992cc8ed04413f0a84900. All integral cells use an upper value of the decreasing (1/t-1/b) factor at the left endpoint and an upper sieve function at the right endpoint (argument rounded downward). Every addition/division is rounded in the required direction. The lower survivor function is evaluated at the downward grid point.

The executed exact result, 4b50a44e3f06b6d346a87ea6ef9a572b63bd4fea, has positive scaled integer margins 1571943508081018, 1416791890762031, and 2928841094545636 at scale 10^18. Both source and output were read back exactly. This verifies the numerical inequality, not the inherited distribution or sieve transfer lemmas. Unconditional P3 and pointwise genuine prime existence have not been established.

The above restricted-support condition and three strict margins are the new mathematical content. Do not file as a solution of the original unbounded target or any registered child.
