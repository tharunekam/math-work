# A uniform rational formulation of the logarithmic triangle rate

Let M_x(n) count white cells in the n²-site triangular cone of a Rule 30 evolution x with white initial negative sites. The following all-integer statement is the unambiguous rate version of the finite 3/14 lower bound:

    for all nonnegative integers a,b such that 14a<3b,
    there is T depending only on a,b such that for every such x and every n≥T,
    a·n·floor(log₂ n) ≤ b·(5M_x(n)−2n²).

In EventualRate.lean the cutoff is 2^exponentThreshold(a,b). To derive it, use the explicit budget H(s)=(6s(2P+1)+9)P, P=2^(s+8). The elementary estimate H(s)≤2^21(s+1)2^(2s) follows by multiplication. For k≥0, l≥2^21(k+1)² and n≥2^[2(k+1)l], one then has (k+1)H(kl)≤n: the polynomial factor is at most l²≤4^l. The finite triangle charge gives

    6k²ln ≤ 14(k+1)(5M_x(n)−2n²)+202(k+1)n+175(k+1).

For exponent q with 2^q≤n choose k=28a+2, D=2(k+1), l=floor(q/D). The slack 3bk²−14a(k+1)² is at least one. Since Dl≤q<Dl+D, absorption of all lower-order terms works once

    q ≥ max[D·2^21(k+1)², b(6k²(k+1)+377(k+1)²)].

Taking q=floor(log₂ n) proves the statement. Since the floor differs from log₂ n by less than one, the usual real logarithm liminf formulation follows. The staged Lean theorem explicitly quantifies T before the initial data. A strict kernel verdict is still pending; the exact parent center-frequency assertion is open.
