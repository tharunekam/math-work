# Exact eight-bin prefix masses at 3/4

For the ordinary totient law let R_Q be the product of (1-1/p) over primes p<=Q independently retained with probability 1/p. For j=-4,...,3 define I(Q,j)=[3/4+j/(16Q),3/4+(j+1)/(16Q)). The companion program computes the eight integer numerators of Pr(R_Q in I(Q,j)) over the common primorial denominator, without rounding a ratio or assuming that all products fit in a floating-point number. The terminal report covers Q=31,47,61,73,89,103,113,127,137,149,157,167. At the largest Q the report includes every one of the 2^37 eligible patterns once. The remaining patterns have 2 or 3 selected and lie outside all bins.

For a fixed pattern with squarefree product m, its exact probability is [product over p<=Q of (1-1/p)]/phi(m). The program orders the atoms separately on the two alternating halves of the available prime list. In a half, adjoining a prime scales the taken subsequence uniformly and leaves the unselected ratios unchanged, so a linear merge preserves order. Sweeping the left half upward leaves a decreasing right-half prefix whose product lies strictly below the prescribed endpoint. Two consecutive strict counts subtract to the required half-open mass. A second recursive algorithm enumerates all patterns, including those selecting 2 and 3, and assigns each leaf directly to a signed bin by integer division. Its eight exact integers agree for Q=31,47,61.

The normalized values below are slopes 16Q times the bin probabilities. The accompanying JSON holds the integers from which they were rounded.

| Q | j=-4 | -3 | -2 | -1 | 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 31 | 0.00004 | 0.12453 | 0.02376 | 0.06191 | 0.00110 | 1.23067 | 0.04391 | 1.10088 |
| 47 | 0.08601 | 0.03571 | 0.06612 | 0.10911 | 0.00260 | 0.09054 | 1.68273 | 0.10317 |
| 61 | 0.04513 | 0.08119 | 0.04124 | 0.10755 | 0.03289 | 0.04346 | 2.13632 | 0.13767 |
| 73 | 0.11101 | 0.08990 | 0.04241 | 0.12783 | 0.04006 | 0.05034 | 0.12523 | 2.37259 |
| 89 | 0.18150 | 0.04757 | 0.08057 | 0.17983 | 0.00953 | 0.05626 | 0.05816 | 0.17952 |
| 103 | 0.01658 | 0.08766 | 0.09068 | 0.17229 | 0.09355 | 0.05904 | 0.06831 | 0.16861 |
| 113 | 0.06113 | 0.04879 | 0.09996 | 0.18504 | 0.10030 | 0.12193 | 0.09490 | 0.02049 |
| 127 | 0.06353 | 0.11372 | 0.05268 | 0.20416 | 0.08123 | 0.16212 | 0.05249 | 0.10481 |
| 137 | 0.07288 | 0.11944 | 0.05756 | 0.21446 | 0.08685 | 0.13936 | 0.08829 | 0.08184 |
| 149 | 0.01988 | 0.12739 | 0.26690 | 0.02597 | 0.09293 | 0.14955 | 0.09190 | 0.09009 |
| 157 | 0.06659 | 0.08773 | 0.27917 | 0.02803 | 0.09682 | 0.11959 | 0.13011 | 0.09276 |
| 167 | 0.07211 | 0.09112 | 0.29485 | 0.03089 | 0.06041 | 0.09909 | 0.16867 | 0.06303 |

At Q=73 the single label m=85=5*17 gives slope 2.300358 in bin j=3, against 2.372587 for the entire bin. Here 4phi(85)-3*85=1. Its distance above 3/4 is 1/340 and it leaves the eight bins for Q>85. At Q=167 the label m=1729=7*13*19 contributes 0.222390 in bin j=-2, against 0.294848 for that bin. Its defect is -3, so its distance below 3/4 is 3/6916. Mertens' theorem gives the following uniform limitation: if x=a/b is nonattained and |R_m-x|<=C/Q for m squarefree with P^+(m)<=Q, then Q times its probability is O_{x,b,C}(1/(|b phi(m)-a m| log Q)). Indeed the defect inequality gives Q/m<=Cb/|b phi(m)-am| and phi(m)/m is bounded away from zero. Thus a nonzero limiting height needs contributions from a number of labels growing at least on the order of log Q. A single good rational approximant can dominate finite scales but cannot supply a nonzero limiting height on its own.

If F'(3/4)=d<infinity, each column converges to d as Q tends to infinity. Here is an elementary linear-cutoff transfer. Work in the additive coordinate -log R, where the centre is y and the full derivative equals (3/4)d. The independent omitted tail T has E T = O(1/(Q log Q)), by partial summation over primes. In particular, for each fixed epsilon>0, Pr(T>epsilon/Q)=O_epsilon(1/log Q). If the full law has bounded upper local density at y, then the cutoff mass of [y-r,y+r] is O(r) uniformly for 1/Q<=r<=r_0: an independent tail at most 1/Q has probability 1-o(1), and the enlarged full interval has this bound. For a fine interval at distance O(1/Q) from y and tail t>epsilon/Q, the relevant translated cutoff interval is contained in a centred ball of radius O(t+1/Q). Integration against the independent tail gives O_epsilon(1/(Q log Q)) for t<=r_0/2. The probability for t>r_0/2 has the same bound by Markov. The remaining tails move the endpoints by at most epsilon/Q. Sandwiching with the full-law derivative and then taking epsilon down to zero gives the assertion, including curved endpoints from the change of coordinates. The table does not determine the limiting slopes.

Run node three-quarter-linear-bins.js to regenerate the exact JSON. The optional module interface exports exactBins, directBins and report.
