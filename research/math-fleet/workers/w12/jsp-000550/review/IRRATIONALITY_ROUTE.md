# Effective irrationality route: tested inputs and remaining gap

The full-support estimates in `general/TRANSPORT_SUPPORT.md` make the center
ratio approach its degree-five limiting root with an exponent arbitrarily
close to 5/2 in the reduced denominator. An effective lower approximation
bound with exponent strictly below 5/2, with explicit constants for each of
the seven roots, would turn that particular argument into an explicit finite
cutoff. Roth's qualitative exponent 2 does not supply such a cutoff.

The primary paper checked is P. Voutier, *Improved Constants for Effective
Irrationality Measures from Hypergeometric Functions*, arXiv:2111.01044v3,
Theorems 2.1 and 2.2 and Table 1:
https://arxiv.org/pdf/2111.01044 . For positive integers a>b it supplies
E=N/(D(sqrt(a)-sqrt(b))^2), Q=D(sqrt(a)+sqrt(b))^2/N, and exponent
1+log(Q)/log(E), when E>1. At n=5 the tabulated log(D) is 1.348 and
N=5^min(v_5(a-b),5/4).

The accompanying numerical diagnostic tests powers t=1,2,3,4 of each root
ratio and rational rescalings p/q with q<=500 and the two nearest p values.
After cancelling gcds, these are the bases (rn/rd)^t*(q/p)^5. Choosing
m=1 or m=2 in the theorem gives exponent mt congruent to +1 or -1 modulo 5;
rational multiplication or inversion then transfers the approximation bound
to the original fifth root, with a changed constant. The numeric diagnostic
does not certify optimality over any unsearched family or over the literature.

| Root ratio | Best diagnostic exponent in this family |
|---|---:|
| 2 | 8.50034567745 |
| 3 | 3.48831343057 |
| 4 | 8.50034567745 |
| 6 | 3.23812032044 |
| 12 | 36.8244181838 |
| 3/2 | 4.85462684797 |
| 4/3 | 4.09656029803 |

None supplies the required exponent below 5/2. Some displayed bounds are
weaker than the elementary degree-five Liouville bound; they are retained
only to show exactly what this direct application produces.

The 2026 ICM lecture *Arithmetic Holonomy Bounds and Effective Diophantine
Approximation*, section 3.2 and Proposition 3.3,
https://epubs.siam.org/doi/10.1137/25M1806776 , was also checked. Its
high-degree asymptotic result has implicit constants and a sufficiently-large
degree hypothesis; it does not give a stated explicit exponent below 5/2 for
the seven degree-five roots here. No finite cutoff is inferred from it.

This is a documented unsuccessful route, not a proof of impossibility of an
effective method, and not a solution of the LCM problem.
