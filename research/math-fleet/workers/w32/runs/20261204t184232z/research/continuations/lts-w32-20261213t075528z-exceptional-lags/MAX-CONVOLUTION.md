# A quantitative max-convolution inequality for arbitrary coupled digit masks

RESEARCH_ONLY. No root acceptance. This theorem strengthens the carry-energy density obstruction: it handles arbitrary exponentially sized submasks of the digit family when the digit alphabet injects into a proper subset of a prime quotient.

## 1. Local weighted inequality

Let C be any nonempty subset of F_p, |C|<=q<p, q>=2. Allow arbitrary nonnegative real weights x_a,y_b on C. Put beta=1/2+1/(64 q^5). Then
    sum_{r in C-C} max_{a-b=r} (x_a y_b)^beta
       >= ((sum_a x_a)(sum_b y_b))^beta.
The maximum of an empty class is zero. The exponent depends only on the alphabet size, not on p or on the particular residues.

Proof. If either total is zero the conclusion is trivial; otherwise normalize both totals to one. Extend x,y by zero to F_p and write u=sqrt(x), v=sqrt(y) as vectors of Euclidean norm one. For each r put m_r=max_{a-b=r} sqrt(x_a y_b) and S_r=sum_{a-b=r} sqrt(x_a y_b)=<u,T_r v>, where T_r shifts the vector by r. Cauchy-Schwarz gives S_r<=1. Each summand x_a y_b is <=m_r sqrt(x_a y_b); hence
    m_r-sum_{a-b=r} x_a y_b >= m_r(1-S_r).
Summing shows F(1/2):=sum_r m_r>=1, with explicit gap lower bound sum_r m_r(1-S_r).

First suppose both weights are concentrated near single residues: s=1-max x<=1/16 and t=1-max y<=1/16. Choose maxima a0,b0, r0=a0-b0. The r0 term at any b in [1/2,5/8] is >=(1-s)(1-t)>=1-s-t. For r!=r0 the pairs (a,b0), a!=a0 give distinct r, with total lower bound (1-t)^b sum_{a!=a0} x_a^b >=(1-t)^b s^b, by subadditivity of powers 0<b<1. Similarly pairs (a0,b), b!=b0 give >=(1-s)^b t^b. The sum of maxima is at least half the sum of these two bounds, even if their residue classes overlap. As s^b>=2 sqrt(2) s and t^b>=2 sqrt(2)t in this range (using 16^(3/8)=2 sqrt(2)), the contribution is >=(15 sqrt(2)/16)(s+t)>=s+t. Thus F(b)>=1 throughout the near-vertex region.

In the remaining region at least one of s,t exceeds 1/16. If s>1/16 there are two distinct a0,a1 with x_a0>=1/q and x_a1>=1/(16q); pair both with a maximum b0 of y, y_b0>=1/q. This gives distinct r1,r2 with m_ri>=1/(4q). If t>1/16 use the symmetric choice. For every nonzero d in F_p,
    ||v-T_d v||_2 >= 1/q.
Indeed choose a maximum v(z)>=1/sqrt(q). The orbit z,z+d,... visits a zero within q steps, since d generates the additive group of prime order p>q and v has at most q nonzero entries. Telescope along that path of length l<=q and apply Cauchy-Schwarz:
    1/q <= v(z)^2 <= l sum_path (v(w)-v(w+d))^2 <= q ||v-T_d v||_2^2.
If both S_r1,S_r2>1-1/(8q^2), each ||u-T_ri v||_2=sqrt(2(1-S_ri))<1/(2q), and the triangle inequality contradicts the shift gap for d=r1-r2. Thus at least one 1-S_ri>=1/(8q^2), and
    F(1/2) >= 1+1/(32q^3).
For 0<=z<=1, beta' >=1/2, the derivative of z^beta' in beta' has magnitude <=2/e<1 (at z=0 use the constant zero). A maximum of finitely many such functions is 1-Lipschitz in beta'; at most q^2 nonempty difference classes occur. Therefore
    F(beta) >= F(1/2)-q^2/(64q^5) >= 1+1/(64q^3)>1.
This and the near-vertex proof establish the inequality. No assumed optimal exponent, continuous minimization or numerical search is used.

## 2. Digit induction with carries and arbitrary quotas

Let gamma,h=conj(gamma) be coprime Gaussian integers, P=N(gamma)>1. Fix a Gaussian prime pi|h of odd rational prime norm p. At each digit position allow an arbitrary alphabet C_j of at most q<p distinct Gaussian digits, injecting modulo pi. The alphabets can vary with position. Evaluate words by the homogeneous numerator sum c_j gamma^j h^(k-j) for k+1 digits.

Endpoint evaluation is injective by reduction modulo pi: highest digit is determined, subtract its term and divide by h, then induct. For arbitrary finite word sets X,Y in this common product (including parity-correlated sets, nonuniform quotas, sparse masks and an anchor alphabet), write V(X,Y) for the number of actual distinct Gaussian difference vectors. Then
    V(X,Y) >= (|X| |Y|)^beta.
Proof by induction on the number of digits. Empty masks trivial; zero digits give one possible word. Partition X,Y by highest digits a,b into lower sets X_a,Y_b. The full differences for fixed a,b are a translate of h times the lower difference vectors, so their cardinality is exactly V(X_a,Y_b). Modulo pi these classes are separated by gamma^k(a-b), since the lower terms contain h and gamma is a unit. Different digit pairs with equal residue can overlap arbitrarily due to carries: retain only the largest actual difference set for each residue. Thus
    V(X,Y) >= sum_r max_{a-b=r mod pi} V(X_a,Y_b)
            >= sum_r max_{a-b=r} (|X_a||Y_b|)^beta
            >= (|X||Y|)^beta.
This is an actual difference-vector statement, not the assertion that formal profiles inject into norms.

## 3. Consequences for the attained squared-distance palette

For balanced masks of size n per color and maximum digit magnitude M bounded, the mixed squared norms are positive (disjointness) and at most X=4M^2(k+1)^2 P^k. As in RESIDUE-GROWTH, each scalar label has <=4 max_{L<=X}tau(L) actual Gaussian difference vectors. Therefore
    K >= n^(2 beta) / [4 max_{1<=L<=X} tau(L)].
If log n>=delta*k for a fixed delta>0 and log P=o(log k) (in particular any fixed angle), the divisor factor is exp(o(k))=n^o(1). Consequently K>=n^(2 beta-o(1)); K/n grows by a fixed positive power of n. This rules out all exponentially sized arbitrary coupled balanced submasks in the triangular digit family at p=5,13,17, and the prior alphabet at p=17. The prior alphabet is NOT injective modulo the selected pi at p=5 or13, so use the weaker carry-energy bound there. For a primitive product of split primes the theorem uses just one selected prime quotient, with q<p and injective digits. Its beta is uniform in the prime and support positions. It excludes slowly growing P even with many widely separated blocks and pair-dependent exact span valuations. Sparse masks with log n=o(k), or noninjective quotient digit alphabets, are not excluded by this consequence.

For generic parameters with exact complex autocorrelation decoding, use the prior GAUSSIAN-MAHLER theorem (ordinary proof): each actual label corresponds to at most 4 e^beta_G normalized Gaussian polynomial shapes, e the coefficient energy, beta_G=log(2)/(2 log((sqrt(17)+1)/4)); at most k+1 shifts. Here e<=4M^2(k+1). This gives another bound without the physical-radius divisor factor,
    K >= n^(2 beta) / [4(k+1)(4M^2(k+1))^beta_G].
In particular generic exact-decoding angles cannot repair arbitrary exponentially sized sparse masks, even if the physical period is very large. This application uses polynomial difference words to upper-bound how many actual Gaussian difference vectors have each label; it does not require injectivity of every formal difference word. Intermediate growing P with exceptional scalar mergers is not covered by either consequence, and the theorem is not a general planar lower bound.

## Review

The key strictness gap uses a prime-order quotient and a proper alphabet; it would fail for a subgroup alphabet with translation-invariant weights. The path to a zero has length at most q, and its adjacent directed edges are distinct, so its squared increments are bounded by the full shift energy. Cauchy-Schwarz and the triangle inequality give the quantitative gap with constants as stated. Near a pair of point masses the two families of off-center residues can overlap; the proof uses half their sum, not disjointness. At beta<=5/8 the power comparison is valid even when s or t is zero (handle that term as zero). The derivative estimate is uniform including z=0 by continuity. The digit induction retains maxima within residue classes, never adds overlapping difference sets. The argument applies to arbitrary actual submasks, not merely positive-density words. Same-worker ordinary proof review; no historical novelty claim or external independent review. The full quantitative theorem is not formalized in Lean; elementary interfaces are staged separately.
