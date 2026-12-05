# A finite all-height sieve for an integral chord

Let a,b,c be distinct primitive positive coefficients. If a rational nonvertical line y=mx+q cuts their cubic at three distinct integral abscissas with integer ordinates, then C=abc divides Δ=(a+b+c)²−4(ab+ac+bc). Indeed its three monic-root symmetric sums are integral. Comparing coefficients with the cubic gives m²≡ab+ac+bc, 2mq≡a+b+c, q²≡1 mod C. Both m and q are rational with integer squares, hence are integers, and squaring the middle congruence gives the divisibility. Collinearity is a separate optional construction for the six-point MathOverflow question.

For raw coefficients Aᵢ=(D′−MKᵢ)/Kᵢ² let g=gcd(Aᵢ). Primitive Vieta divisibility implies ∏Aᵢ divides g[(ΣAᵢ)²−4Σᵢ<ⱼ AᵢAⱼ]. Furthermore g divides G=M gcd(K₂−K₁,K₃−K₁) because g divides every D′−MKᵢ. In particular, reducing modulo Aᵢ yields Aᵢ|G(Aⱼ−Aₖ)². Multiply by the square Kⱼ⁴Kₖ⁴ and substitute D′≡MKᵢ mod Aᵢ. The result is

    Aᵢ | G [M(Kₖ−Kⱼ)((Kₖ+Kⱼ)Kᵢ−KⱼKₖ)]².

At least one of these constants is nonzero: vanishing for i says 1/Kᵢ=1/Kⱼ+1/Kₖ, which cannot hold for two distinct indices. Enumerating all positive divisors of the smallest-divisor-count nonzero constant gives a finite list of D′=MKᵢ+Kᵢ² Aᵢ, with no height truncation even when Δ=0. The code rechecks the CRT, distinct slopes and exact primitive divisibility before examining any marked inputs.

The 86 recovered two-mark presentations (including the new (3,67,84)) gave zero primitive Vieta candidates. The separate common-denominator M∈{1,2}, max |Kᵢ|≤36 search restricts to gcd(K)=1, all odd K for M=2, at least two positive pair sums and consistent anchor CRT congruences. Its 13,401 presentations also gave zero primitive Vieta candidates at every anchor height. This does not restrict points that do not arise as three integral abscissas on one secant.
