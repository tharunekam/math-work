# Ambient collars for a 12,792-generator physical cone and all original pole-298 segments

Let \(G\) be the original sixteen-site Vega graph, and write \(\beta(w)\) for the minimum unordered edge energy of a half of a unit-mass weighting \(w\). Set
\[
        g=\frac{1}{1\,300\,000\,000\,000}.
\]
If the total variation distance from \(w\) to any of the following sets is at most \(g\), then \(\beta(w)\le 1/50\).

* The entire full-dimensional cone of 12,792 original pole-298 rays in the positive diagonal-scaling certificate, intersected with the mass-one hyperplane, or its original reflected copy.
* Any normalized segment between two of the 14,367 original pole-298 rays. These are 103,198,161 segments, including segments that are not faces.

In both statements equality holds precisely when the positive weighted graph is a complete pentagon blow-up with five parts of mass \(1/5\). The nearby weighting can be any physical weighting on \(G\).

## Concentration in the full spectral cone

Use the original integer certificate in *Pole-298-global-compared-regions.md*. Let \(\eta=1/50-\beta(w)\) for a point in the normalized spectral cone. Every point has a representation with at most sixteen normalized original ray coefficients \(\lambda_i\). In the positive diagonal scaling, write \(d_i\) for its nonnegative scaled row margin divided by primitive mass squared and by the ticket denominator. The original receipt bounds the sum of the sixteen largest reciprocals of positive rates by \(K=643097\). The diagonal-scaling identity gives
\[
   \eta\ge \frac1{200}\sum_{d_i>0} d_i\lambda_i^2.
\]
Therefore the total mass \(u=\sum_{d_i>0}\lambda_i\) satisfies \(u^2\le200K\eta\), by Cauchy–Schwarz. The full physical quadratic also retains each positive cross entry after removing the negative-cross comparison matrix. Between two zero rows from different zero-cross cliques, with a strictly positive cross entry, the normalized cross coefficient before the factor \(1/200\) is at least \(c=19153/241200\). Only the strictly positive dyads are used below.

Suppose \(\eta<g\). Then \(u<199/20000\). Set \(t=1/30000\). Among the fifteen zero rows, any two of mass greater than \(t\) must have zero cross, since \(ct^2/100>g\). Their indices form a clique in the original zero-cross graph. Its maximal cliques are the five complete balanced pentagon pieces and one exceptional pair of rays \(11991,11997\); no edge of the zero-cross graph connects this pair with another zero row.

Let \(e\) be the total exceptional mass and \(b\) the total mass on all other zero rows. The residual includes at least \(c e b/100\). If \(e\ge1/4\), this yields \(b\le400\eta/c<10^{-7}\). Project the weighting to the exceptional pair by deleting all other coefficients and renormalizing. This changes total variation by at most \(u+b\). Both exceptional primitive masses are 20. The same doubled vector
\[
        (2,2,0,2,2,0,0,0,0,0,4,0,0,6,0,2)
\]
is a genuine physical half at both endpoints. Its residual matrix has four entries equal to 400, so its deficit is \(1/200\) throughout their entire normalized segment. At the original point, the minimum-half energy can increase by at most \((u+b)/2\): trim a minimizing half to common capacities and refill to one half, paying at most \(1/2\) per unit. Since \((199/20000+10^{-7})/2+g<1/200\), this contradicts \(\eta<g\).

It remains that \(e<1/4\). The retained zero rows of mass greater than \(t\) include a nonexceptional row, since \(u+15t+1/4<1\). Hence they belong to one of the five balanced cliques. The normalized weighting on this clique has an actual completely joined pentagon core with all five masses \(1/5\). The given point is within \(u+15t\) of this normalized weighting. Because \(199/20000+15t+g<4/115=1/5-19/115\), every further perturbation of size at most \(g\) retains all five core masses above \(19/115\). The degree-free thick-core theorem at worker revision ab193554dc168e53c14ac59281f02310ee8cff73 gives the bound and its equality case. If instead \(\eta\ge g\), the transport estimate directly leaves deficit at least \(g/2\). This proves the full-dimensional result and its physical reflection.

## Integral interpolation on every original segment

The checker rebuilds the original extreme rays from the 31 reduced source inequalities, after replaying every omitted original guard's Farkas implication. It re-evaluates all 14,367 original individual half witnesses on the physical graph. Exactly 26 of these have zero residual; they are the previously identified balanced pentagon rays. The least positive normalized deficit among the remaining 14,341 witnesses is exactly \(1/625\), attained on eight listed rays. The largest primitive total mass is \(B=280\).

Parameterize a normalized segment by its endpoint masses \(\lambda,1-\lambda\). Within \(s=1/320\) of either endpoint, either its strict \(1/625\) margin retains more than \(g\) after transport or its balanced pentagon core survives since \(s+g<4/115\). Assume henceforth that both coefficients are at least \(s\).

The original segment replay assigns each pair to one of the four diagonal-scaling regions (including their physical reflections), to an explicit strictly positive physical interpolation, or to an entire balanced segment. The preceding full-dimensional argument covers the preserving cone. Each of the three strict regions has uniform deficit at least \(80219/500000000000\). The last 92 explicitly balanced segments retain their core under the stated perturbation.

For a strict physical interpolation with primitive endpoint masses \(m,n\) and doubled halves \(z,y\), the normalized deficit of that particular law is \(v^\mathsf T Rv/200\), with \(v=(\lambda/m,(1-\lambda)/n)\) and
\[
 R=\begin{pmatrix}a&c'\\c'&b'\end{pmatrix},\quad
 a=4m^2-25z^\mathsf T Gz,\quad
 b'=4n^2-25y^\mathsf T Gy,\quad
 c'=4mn-25z^\mathsf T Gy .
\]
The original checker verifies nonnegative integer diagonals and strict positivity for every positive combination. If \(c'\ge0\), some coefficient is positive. A positive diagonal is an even integer, since \(G\) is the symmetric adjacency matrix of a simple graph. A positive mixed coefficient contributes twice its value. The deficit is consequently at least \(s^2/(100B^2)>g\).

If \(c'<0\), then \(ab'-(c')^2>0\). It is an integer multiple of 25: reduce each of the three entries modulo 25 to the corresponding entry of the rank-one matrix \(4(m,n)^\mathsf T(m,n)\). Thus the determinant is at least 25. Since \(a+b'\le 8B^2\), the smaller eigenvalue is at least \(25/(8B^2)\). Also \(\|v\|^2\ge1/(2B^2)\). The deficit is at least \(25/(3200B^4)>g\). The same mass-transport and thick-core alternatives finish the proof.

The converse equality statement follows from the original physical half calculation on a balanced complete pentagon. For a full replay, execute the following command in the present certificate directory. The program independently recomputes the new endpoint data and exceptional law, reads the exact original covering, cross and scaling receipts, and checks all new quantitative comparisons with integer arithmetic.

~~~sh
node verify-pole-298-spectral-secant-collars.mjs
~~~
