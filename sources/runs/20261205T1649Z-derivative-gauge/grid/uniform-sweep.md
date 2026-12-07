# Eight translated windows over an interval of centres

For x in [5/8,7/8], h=2^(−k), and each integer j from −4 through 3, let A_(k,j)(x) be the probability of [x+jh,x+(j+1)h) under the finite totient-ratio law with primes p≤h^(−30/43), divided by h. On each chosen set of scales find the least possible maximum of |A_(k,j)(x)−L|/L over all such x and all L>0. These are exact finite extremal problems.

| k | Minimum relative error | A minimizing centre |
|---|---:|---:|
| 6 | 242/257 | 14/19 |
| 7 | 27074/33817 | 195/256 |
| 8 | 426294533555/1695140354933 | 757/1077 |
| 6, 7 and 8 with a common slope | 3128817205895/3233553012729 | 341/464 |

The common optimum is approximately 0.9676096831, attained with L=31838060433024/68549585572853. It allows an arbitrary positive slope in the optimization.

The probability of a prime pattern has denominator ∏p and numerator ∏(p−1) over the unselected primes. Enumerating the patterns gives rational atoms a with integer weights. As the centre increases, membership can change only at the rational numbers a−jh. For the half-open convention the old membership prevails at the breakpoint itself. Initialize at 5/8, evaluate each breakpoint before updating, and include 7/8. Between breakpoints all eight masses are constant. At a fixed centre with smallest normalized mass m and largest M, minimize over L by taking (m+M)/2 if M>0. This gives (M−m)/(M+m). When M=m=0 the error is one for every L>0. Apply the same argument to the combined vector of 24 masses.

The sweep processed 41,504 distinct joint crossings in [5/8,7/8). Independent direct enumeration reproduced the k=6 minimum at all 217 breakpoints and endpoints. Direct rational atom sums also verified every reported witness. Run `python3 uniform-exact-sweep.py` to reproduce the transcript. The finite scales place no upper bound on how late convergence might begin at an individual centre.
