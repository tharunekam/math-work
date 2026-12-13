# Private rational CRT digits: line-conditional entropy obstruction

RESEARCH ONLY. Exact root Erdos661.erdos_661 remains open. Generation 167, acquired at 48f0f518151567ee8ddab6780e8981058d3aab8e from worker head 41f306864d7f53139231ac093a53095cccd69f35. This is a different construction from the equal-norm single-orientation lifts and long progression sieve: the weights here are rational scalar CRT weights and there need not be a long progression in the ambient set. The current site has another public participant; no site filing is made.

## Construction and primitive support

Let S_j be finite sets of Gaussian integers, 1<=j<=b. Choose pairwise coprime positive integers Q_j, each a product of split primes, and P=product Q_j, w_j=P/Q_j. Assume each prime in Q_j exceeds the maximum squared norm of a local difference and Q_j exceeds twice the maximum absolute coordinate of any local difference. Embed a word a by Phi(a)=sum_j w_j a_j. Reduction modulo Q_j recovers its j-th local digit up to the known unit w_j, hence the embedding and the local-difference-word embedding are injective. (The coordinate bound is for comparing two difference words.) In particular the ambient cardinality is M=product m_j, m_j=|S_j|.

Use a local rectangle of size 2 by q, q>=3, or a square of side 2 or 3 rotated/scaled by 1+i. Color a word by the parity of the sum of its original, pre-rotation coordinates. If some local seed has even cardinality, the two full colors each have n=M/2, by the bijection on that seed's parity classes. Any balanced submasks remain disjoint. The full configuration has R/P <= sum_j max_{s in S_j}|s|/Q_j. Choose arbitrarily widely separated prime blocks with unbounded sum(log p/p), with the individual primes larger than all required local bounds, using divergence over split primes (as in the previous tail argument). This makes R/P arbitrarily small. Every selected prime p in Q_j divides the actual squared distance precisely when the local j-th difference is zero, because the local integer squared norm is less than p. For b>=2, single-slot unit steps give both divisibility and nondivisibility witnesses for every prime. In mixed square/strip masks, their squared labels are either w_j^2 (strips) or 2w_j^2 (rotated squares). Their gcd is 1: for every p|P the j-slot witness is a unit at p, and a strip label is odd when Q_j are odd. For an all-rotated-square mask the common Gaussian factor 1+i can be removed by similarity. Full construction only; arbitrary submasks need not preserve these gcd and support witnesses.

## Actual palette inequality, no height or density assumption

For each seed let D_j=S_j-S_j. Write r_j(d)>0 for its ordered difference multiplicity, t=N(d), s=Re(d). Define r_j(t,s)=sum of r_j(d) over these two invariants, and r_j(t)=sum_s r_j(t,s). Let lambda_j(t,s)>=0 be any choice of probability distribution on the attained projections s for each attained t.

For any A,B contained in the embedded ambient set, let K count their actual attained squared distances. If d is an attained difference word, its label L=N(Phi(d)) obeys
L = w_j^2 N(d_j) mod Q_j.
Therefore equality of labels implies equality of the complete vector t=(N(d_j))_j, since each local squared norm lies in [0,Q_j). This is an exact disjoint partition of the actual palette, not an upper envelope.

Fix one signature t. For a fixed vector s=(Re(d_j))_j, all the corresponding attained difference vectors Phi(d) lie on a single vertical line (real part sum w_j s_j). Each circle about zero intersects this line in at most two points, including the zero-radius and tangent cases. Injectivity of the difference embedding gives K_t >= (1/2) times the number of attained words with this (t,s). Average this inequality with the probability product of lambda_j(t_j,s_j); sum over t. Finally, an attained word d can be represented by at most product r_j(d_j) ordered pairs, even if the masks are coupled or sparse. Thus

  K >= (1/2) sum_{d attained} product_j lambda_j(t_j,s_j)
    >= (1/2) sum_{(a,b) in A x B} product_j [lambda_j(t_j,s_j)/r_j(d_j)].     (1)

The projection vector itself need not be decoded from a label. It is only fixed within each application of the line-circle bound. The proof never assumes that all local combinations are present in arbitrary submasks.

Taking lambda_j(t,s)=r_j(t,s)/r_j(t) is the natural logarithmic-mean optimizer under independent uniform local pairs. If d_j is their difference, define Z_j=log(m_j lambda_j(t,s)/r_j(d_j)). Its expectation is

  E Z_j = H(T_j)+H(D_j|T_j,S_j^proj)-log m_j,

by the chain rule for entropy and Pr(D=d)=r(d)/m_j^2. Here T=N(D) and S^proj=Re(D). This score is a LOWER-bound tool. A negative score does not give a palette upper bound.

## Explicit mixed short-digit theorem

Use rotated squares of side 2 or 3 (rotation by 1+i), or unrotated 2-by-q rectangles with arbitrary integer q>=3. The direction of projection is common: for a rotated square Re(d)=original x-y; its circle-line reflection has the same difference multiplicity. Replacing y by -y preserves the full distribution, so counts may be computed using x+y.

For side 2, with the optimal lambda, the local factor m lambda/r is 1 on 14 of 16 ordered local pairs and 2 on the remaining two. The mean score is log(2)/8>1/16. For side 3 the full ordered-pair factor histogram is:
9/4:2; 9/8:24; 3/2:12; 9/2:2; 9/16:8; 3/4:24; 1:9.
The product of these 81 factors is 3^108/2^170>2. Thus E Z>log(2)/81>1/162. Both square scores are between -1 and 2.

For a strip S={0,1}x{0,...,q-1}, use uniform lambda on the projections for each local norm instead. Put d=(x,y), u=|y|/q. Except at t=1, the number of possible x-projections is one if x=0 and two otherwise. At t=1 it is three. Indeed the only coincidence between integer squares k^2 and ell^2+1 with k,ell>=0 is (k,ell)=(1,0). The representation count is (2-|x|)(q-|y|). Consequently the local factor is q/(q-|y|) except for the t=1 cases; multiply by 1/3 if x=0, |y|=1, or by 2/3 if |x|=1,y=0.

A bounded score below its logarithm is
  V=u+u^2/2 - (7/6) 1_{x=0, |y|=1} - (1/2) 1_{|x|=1,y=0}.
This uses -log(1-u)>=u+u^2/2, log 3<7/6 and log(3/2)<1/2. The former log bound follows by the first four terms in the exponential series. The independent uniform local-pair expectations of u,u^2 are (q^2-1)/(3q^2),(q^2-1)/(6q^2). The exceptional probabilities are (q-1)/q^2 and 1/(2q). Hence E V >= 5/12*(1-1/q^2)-(7/6)*(q-1)/q^2-1/(4q) >= 1/36 for q>=3 (bound the three terms by their values at q=3). Also -7/6<=V<=3/2. This estimate is uniform in q, no matter how quickly the local side lengths grow.

Take V_j=Z_j for squares and the bounded score above for strips. All V_j lie in [-7/6,2], have expectation at least 1/162, and under independent uniform pairs from the full ambient set are independent. Hoeffding with the enlarged interval of width 4 gives
  Pr(sum V_j < b/324) <= exp(-b/839808).
Let alpha=|A|/M, beta=|B|/M. If alpha beta >= 2 exp(-b/839808), at least half the actual A x B edges have sum V_j>=b/324: there are at most M^2 exp(-b/839808) bad edges in the entire ambient pair space. Applying (1) to just these edges yields

  K >= |A||B| exp(b/324)/(4M).                                (2)

For balanced arbitrary fixed-positive-density masks n>=c M, K/n>=c exp(b/324)/4. This excludes root-scale compression as b grows, even with arbitrarily uneven prime products, unbounded physical height, and varying strip lengths. It also covers exponentially vanishing densities subject to the displayed quantitative condition and useful resulting lower bound. This does not uniformly exclude every possible accuracy-dependent H when the ambient density can be arbitrarily small as a function of the accuracy. It does exclude each fixed positive density in this specific construction; if a sequence of fixed-H certificates stays at a fixed positive ambient density and b tends to infinity then (2) eventually exceeds the larger-side scale. Do not infer the unrestricted root or a uniform-in-H result.

## Full-mask strengthening and remaining direction

For full parity masks, any local difference tuple of odd total original parity is attained by a mixed pair in at least one orientation. Squared distances ignore orientation. For each local norm t choose a projection line carrying the maximum number c_j(t) of local differences (one or two). Then (1) strengthens to
  K >= (1/4)[product_j (C_even,j+C_odd,j) - product_j(C_even,j-C_odd,j)],
where C_even,C_odd sum c_j(t) in the two parity classes. This includes all mixed pairs, not only designated edges. For unrotated square side q, c(0)=1 and c(t)=2 for nonzero t when projecting along x+y: choose (a,b),(b,a) if unequal; for a=b use (a,-a),(-a,a). The corresponding weight 2 times the number of local attained norms minus one exceeds q^2 for q=2,...,10 (finite exact calculation). The full parity statement does not apply unchanged if one color is trimmed to balance an odd ambient cardinality; (1) still does.

Squares of side >=4 already have negative logarithmic score for this diagonal choice (at q=4), so the entropy argument above does not close all larger short-digit seeds. Investigate actual scalar mergers there, or more varied seeds, rather than viewing a negative score as evidence of compression. No asymptotic positive certificate yet.

Review: the CRT step uses Q_j coprimality, not a false inference from norm residue alone to the point. The projection probability sums to one conditional on each entire norm signature. Multiplicity r_j bounds actual ordered edge representations; the denominator is not a necessary-condition envelope. The concentration estimate uses the uniform FULL product only and restricts the bad-pair count, so no independence of the coupled masks is assumed. This proof and the planned replay are same-worker review, not external review. No official root acceptance or publication.
