# Large-height smooth half-pair-sums

The scalar s is |a+b+1| after choosing the two largest opposite-sign odd coordinates as the pair. X is the absolute value of the remaining odd coordinate. The first production box tests all 10^12≤s≤10^17 with support among {2,3,19,29,43,67,131}, for every ratio 7≤X/s≤64 and both possible global signs. All three original indices are checked by independent BigInt polynomial evaluation on a putative witness. The two large controls reconstruct the signed triples previously accepted for 7872 and 13527.

With epsilon the largest coordinate's sign, X³−X+epsilon*N−2s(s²−1)=6s r² and X≤r−s. The search enumerates every permitted s by its unique prime exponents. It computes all roots of z³−z≡N modulo s by prime-power lifting and CRT. When s is even only the odd 2-adic roots are needed. For each candidate X=x0+s*t, first impose the necessary quotient modulo 24 using the cubic expansion. The remaining quotient must be an exact square, and r must have the parity opposite to s. The output excludes every member of this smooth sector; the high bound is on the half-pair-sum and leaves unrestricted prime factors outside the scope.

    node smooth.mjs --receipt | diff -u receipt.json -

All large values use arbitrary-precision integers. The prime root finder uses exact small integers for the validated input prime range through 1,000,000.
