# Multiscale collision excess without an alphabet-size penalty

Ordinary proof; not an unrestricted distance lower bound and not the root. Let disjoint A,B in Z[i] each have n>=2 points, and let X bound all positive cross norms. For a Gaussian prime ideal lambda and exponent j>=1, let h=N(lambda)^j, let a_t,b_t count the colors in each residue class modulo lambda^j, and write
q(lambda,j)=sum_t a_t b_t/n^2,
e(lambda,j)=(sum_t (a_t^2+b_t^2)-2n)/(2n^2).
The diagonal terms have been removed only from e. The exact identity
e=q-1/n+sum_t(a_t-b_t)^2/(2n^2)
follows by expanding the square. Cauchy--Schwarz for h classes and nonnegative off-diagonal counts give e>=beta=max(0,1/h-1/n).
Hence
e-beta >= max(0,q-max(1/n,1/h)).
This is a clipped excess, not the difference of two sums with potentially many negative terms. Including the squared occupancy imbalance in q makes the inequality an equality, since e>=beta.

All same-color differences have norm <=4X by the triangle inequality using any opposite pin. Unique Gaussian ideal factorization and summation over j give
sum_(lambda,j) log N(lambda) e(lambda,j)
= [sum_(a != a') log N(a-a') + sum_(b != b') log N(b-b')]/(2n^2)
<= log(4X).
The sum of log N(lambda)*beta over all lambda,j is log n+O(1), with an absolute bounded error. Indeed the prime-power Mertens estimate proved from Gaussian ideal counting in the earlier log-collision note gives sum_(h<=n) log N(lambda)/h=log n+O(1); subtract (1/n)sum_(h<=n) log N(lambda)=O(1) by Chebyshev. This proof includes inert and ramified primes as well as split primes. Therefore
sum_(lambda,j) log N(lambda) max(0,q(lambda,j)-max(1/n,1/h))
<= log(4X/n)+O(1).
All summands on the left are nonnegative. There is no cost proportional to the total logarithms of tagged primes or their total weighted reciprocal mass. The sum is finite because q vanishes beyond X (distinct colors), and beta vanishes when h>=n.

For a split rational prime p let Q_p be the probability over the actual n^2 ordered cross pairs that p divides the squared distance. The two prime-ideal collision events cover this event. Using max(0,x)+max(0,y)>=max(0,x+y), the j=1 version gives the necessary condition
sum_(p split) log p * max(0,Q_p-2 max(1/n,1/p)) <= log(4X/n)+O(1).
It is valid simultaneously across arbitrarily separated blocks.

For a proposed positive scalar support S subset [1,X], write Q_p(mu)=sum_(s in S, p|s) mu(s), with mu a probability distribution (the realized pair distribution is one such mu). A finite linear-programming test minimizes the above clipped weighted sum over mu. Its dual test is: for any 0<=w_p<=log p on a finite set of split primes,
min_(s in S) sum_(p|s) w_p - 2 sum_p w_p max(1/n,1/p) <= log(4X/n)+O(1).
This inequality also follows directly by averaging the minimum over the actual pair distribution and bounding each excess. The finite LP equality follows by introducing an epigraph variable for each positive part and the elementary LP duality theorem; the direct test needs no LP theorem. It permits fractional weighting of arbitrary prime blocks. If the actual spectrum has omitted some values in a scalar envelope, testing the entire envelope may be weaker. It cannot by itself certify small actual palettes or eliminate configurations with small clipped excess.

Separate proof check: the same-color count includes ordered pairs and the factor 2n removes exactly both sets of diagonal pairs. Gaussian norm multiplicativity supplies log N(lambda) once for each exponent reached, not log h. Every nonzero Gaussian integer has norm at least 1, so the sum may be extended by zeros. All prime powers with h<=n are included in the baseline; subtracting the diagonal correction only there keeps the absolute error bounded. No assumption about the CRT period, coordinate orientation, or uniform residue distributions is used. For each p, the two orientations may overlap, which only weakens the union lower bound used above. This review is a second proof pass by the same worker, not an external reviewer. The finite occupancy clipping inequality is isolated for Lean checking.
