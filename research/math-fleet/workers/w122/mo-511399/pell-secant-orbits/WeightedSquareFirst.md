# A weighted four-input specialization

Set N=n², take a positive divisor a of N with H=N/a>1, and set b=N−1, c=(a+1)N²−1. Input 1 always works since 1+b=n² and 1+c=(a+1)N². The positive regular input is N+H+1. At H the factors give

    (1+aH)(1+bH)(1+cH)=(N+1)² [1+H(N−1)][1+(a+1)H(N−1)].

The last two brackets have gcd G=gcd(H−1,N). Indeed their difference is N(N−1), and the first bracket is coprime to N−1. Both brackets divided by G must individually be perfect squares. Every choice 2≤n≤1000000 and every H>1 dividing n² was tested directly, totaling 72,858,790 pairs. Exactly n=4,a=2 has this mark in that range. It gives (2,15,767) at 1,8,25, and the weighted secant from 8 gives 416. This is a bounded specialization result.

For 2≤n≤600 all positive third coefficients c greater than the two fixed coefficients and at most 10^150 were also tested for the two named heights 1,H using the complete two-height solver, without requiring the displayed formula for c. There were 11,358 parameter choices, 180,252 norm streams and 285 coefficient incidences. The same curve was the only one reaching four in the stated follow-on inputs. The group-translation pass through all 69,205 previously generated weighted normalized models also recovers the published fifth 17,480,760 for (1,5,26). No sixth was found.
