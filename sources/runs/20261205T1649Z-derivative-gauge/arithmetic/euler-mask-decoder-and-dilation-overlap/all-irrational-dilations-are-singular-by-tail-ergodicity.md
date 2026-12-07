# Every irrational multiplicative translate of the ordinary Euler law is singular

## Statement

Let P be the product of independent Bernoulli measures on masks indexed by primes, with P(b_p=1)=1/p. Set e_p=(p-1)/p and R(b)=product e_p^{b_p}. The product converges to a positive value almost surely by the convergence of sum_p (-log e_p)/p. Write mu for its distribution and S_c(x)=cx, for c>0.

For every real c>0, mu and (S_c)_*mu fail to be mutually singular exactly when c=product e_p^{j_p} for a finite vector with coordinates in {-1,0,1}. In these cases the forced-bit formula in the companion decoder paper gives the complete common submeasure. In particular every irrational dilation is mutually singular, regardless of irrationality exponent. This is a measure-class theorem. The finite positive first derivative problem remains open.

## Input and rational equivariance

The companion paper at blob b4fdf56bc7e0c045f3e4f9430da559cb08ff11fa proves that a Borel decoder D satisfies D(R(b))=b for P-almost all b. Take a common conull set for this identity and its countably many images under finite coordinate changes. It also proves that for a rational q with Euler exponent vector j(q), every component with a source bit pattern incompatible with the flip b -> b+j(q) is singular to mu after multiplication by q. Such a j(q) is unique by eliminating the largest prime successively. On the compatible component the finite change is nonsingular and R(b+j(q))=qR(b).

Consequently for every finite measure omega with omega << mu and (S_q)_*omega << mu,
    
    D(qx) - D(x) = j(q)                 omega-almost everywhere.

Indeed the restriction of omega to any incompatible decoded source pattern has singular q-translate by the input, and absolutely continuous q-translate by domination. It vanishes. On compatible patterns, the endpoint is obtained by the relevant finite coordinate flip on a conull set of source masks and therefore is decoded exactly. This proves the assertion simultaneously on all coordinates, including those away from the support of j(q).

## Promoting a common part to a mask cocycle

Suppose mu and (S_c)_*mu are not mutually singular. Write the Lebesgue decomposition of (S_c)_*mu with respect to mu and choose a Borel set H of zero mu measure carrying the singular part. Then A={b:cR(b) not in H} has positive P measure and (cR)_*(P restricted to A)<<mu. Set T(b)=D(cR(b)) on A. We have T_*(P restricted to A)<<P, because D_*mu=P, and R(T(b))=cR(b) for almost every b in A. Discard any product convergence exceptions.

Let g be a finite bit flip. Partition A intersect g^{-1}A by the finitely many possible input words on the coordinates moved by g. On each piece B the vector u=gb-b is constant and q=R(gb)/R(b)=product e_p^{u_p} is rational. Put omega=(cR)_*(P restricted to B). Both omega and (S_q)_*omega are absolutely continuous relative to mu. For the latter, use (S_q)_*omega=(cR)_*g_*(P restricted to B), with g_*(P restricted to B)<<P restricted to A, since every finite bit flip is nonsingular. Thus rational equivariance yields T(gb)-T(b)=gb-b for P-almost every b in B. Taking all pieces and all finite flips gives

    Delta(gb)=Delta(b),    Delta(b)=T(b)-b,

on the relation induced on A by finite bit changes, up to null sets. All countably many exceptions may be saturated by finite flips and removed without changing P(A).

## Ergodicity on a positive, possibly noninvariant domain

A set of masks invariant under every finite flip belongs to the tail sigma field and hence has probability zero or one by Kolmogorov's zero-one law. For completeness, membership is constant on every finite-prefix fiber, and taking the all-zero section of that prefix expresses the invariant Borel set in the sigma field of the complementary coordinates. The relation restricted to A remains ergodic. For a relatively invariant measurable set B within A, its countable saturation and that of A minus B are disjoint after the simultaneous removal of null exceptions. If both pieces had positive probability, their saturations would be disjoint invariant conull sets. Thus each coordinate of Delta is almost surely constant on A. Intersecting the resulting countably many full sets gives a fixed vector j in {-1,0,1}^primes.

Infinitely many entries j_p=-1 would force all the corresponding source bits to be 1 on A. A fixed infinite set of required marks has probability zero, since each has probability at most 1/2 independently. Infinitely many j_p=1 would force the analogous event for the target masks, contradicting T_*(P restricted to A)<<P. Therefore j has finite support, and c=R(T(b))/R(b)=product e_p^{j_p} on A. Conversely each such finite j has a compatible positive-probability cylinder, on which the nonsingular flip explicitly produces a common submeasure. This proves the classification.

The argument uses the rational separation and inversion proved in the companion paper, then only countable nonsingularity, absolute continuity and independent tail ergodicity. It imposes no Diophantine condition on c.
