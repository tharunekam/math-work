# One more delay-equation correction to the balanced P4 exclusion

2026-12-08. Independent W47 analytic lane. This is a written deduction from the earlier P4 estimates, not a new distribution theorem, Lean theorem or solution of the registered target.

Retain exactly the quantifiers and hypotheses of SHARPER-SIGMA.md at 4af2028dbd9d3cd2801aaa118fc6bda8132dc68b. The two positive-proportion squarefree private nonaxis P4 guarantees improve to:
- P^-(r)>X^.09 and P^+(r)>X^.501466;
- P^-(r)>X^.103 and P^+(r)>X^.500225.
The root and supplied small original offset are the same as in that argument. The two rows may apply to different positive proportions.

## Additional rigorous scalar correction

Write H(x)=sigma_2(2x), C=e^(-2 gamma)/2 and L(x)=4x²-2x² log x-4x+1. We use the previous exact delay equation and H(y)=C L(y) for 1<=y<=2. On 2<=x<=3 integration of (H(x)/x²)'=-2H(x-1)/x³ gives the exact identity

 H(x)/C=L(x)+2x² integral_2^x D(u-1)/u³ du,

where D(v)=v²-L(v)=2v² log v-3v²+4v-1. At v=1, D,D',D'' all vanish, and D'''(v)=4/v. For 1<=v<=x-1, Taylor's integral remainder yields D(v)>=2(v-1)^3/[3(x-1)]. Since u^-3>=x^-3, integration gives

 H(x)/C >= L(x)+(x-2)^4/[3x(x-1)].

This is positive at both verified scalar points. It is a lower bound, not an asserted exact formula on the whole interval.

We may improve the prior e^gamma<1.8 bound as well. For each k>=n,
 log(1+1/k)-1/(k+1)=integral_k^{k+1}(1/t-1/(k+1))dt >=1/[2(k+1)^2].
Summing and comparing with the integral from n+1 to infinity gives H_n-log n-gamma>=1/[2(n+1)]. With n=32, exact rational atanh bounds for log 2 imply gamma<.57761. A rational exponential series with a geometric majorant for its tail then gives exp(gamma)<1.782. Thus replace 3.6 by 3.564 in the normalized high-prime coefficient.

Finally retain the actual integral log(beta/ell) in the earlier Gallagher approximation (LARGEST-FACTOR-P4.md section 3), rather than bounding it by (beta-ell)/ell. With B=.9999, ell=1.99999-3beta, x=(B-beta)/(2a), define K=3.564/[a(L(x)+(x-2)^4/(3x(x-1)))]. The lost normalized positive weight of the balanced survivors is at most (K+.001)log(beta/ell)/4+.0001; the same additional .0001 covers squareful removal. The new proof uses precisely the same local-product approximation and all previous analytic distribution and sieve input.

## Exact check

The standalone BigInt rational source verify-delay-correction.js at 1f5208af2cb30ef8acd0d472e6c00391d1867299 uses 40 positive atanh terms, a rigorous geometric tail and 20 exponential terms with a rigorous tail. It verifies each interval containment and the strict remaining weighted margin, using the previous pinned T and f bounds. Receipt d005ff9ecdd703e017a5f62e952ab927e1bd6fd8. The lower margins after the two .0001 allowances exceed .000209339184 (a=.09) and .000029859675 (a=.103), respectively. All arithmetic comparisons are exact, not decided by rounded display.

The earlier first/second moment and deletion arguments transfer with new positive constants. This modestly excludes more of the balanced four-factor profile; it does not eliminate all four-factor configurations. No new P3 or genuine-prime claim follows. The inherited analytic sieve estimates are not independently verified here. Do not file this auxiliary result as a registered solution.
