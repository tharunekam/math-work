# A common cofactor at every descendant depth

Let N be odd, let q₀≥3 divide N properly, and suppose each odd next value t divides q+1 with quotient d≥2. Set p=N/q₀>1. For every node t there exist integers H>K≥0 with N+K=Ht and p dividing both H and K. Initially take H=p and K=0. On q+1=dt, replace H,K by Hd,K+H. Since K<H and d≥2 this preserves the strict inequality, and both new coefficients remain multiples of p.

Put Z=H+K. The two identities N+Z=H(t+1) and 2N−Z(t−1)=(H−K)(t+1)>0 imply Z>0 and Z(t−1)<2N. Suppose M=2^m, m≥2, divides t+1. The least positive residue u=M−(N mod M) gives Z=u+Ms for a nonnegative integer s. Since t≥M−1, Z≤floor((2N−1)/(M−2)). Finally p divides N and Z. Because p is odd, p divides (N+Z)/M=(N+u)/M+s. The contiguous integers from D=(N+u)/M through D+floor((floor((2N−1)/(M−2))−u)/M) therefore include a nonunit modulo N. An empty interval already excludes M. A product of this full interval with gcd one excludes M from t+1 at every depth.

This reasoning applies to every prime divisor of each layer once the layer is known to be composite. The three Fermat witnesses in the plan establish compositeness for A, B and C. A possible nonunit in a progression product is independently a candidate factor and does not by itself certify an achievable chain.
