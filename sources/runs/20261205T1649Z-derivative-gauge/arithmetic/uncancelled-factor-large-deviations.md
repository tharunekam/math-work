# Exact logarithmic probabilities for the uncancelled Euler factor

For independent prime marks of means 1/p put m=∏_{p≤H}p^{Bₚ}, R=φ(m)/m, G=gcd(m,φ(m)), and d=m/G. A prime dividing d is a selected prime s for which no selected p is 1 modulo s. We call these primes the roots. Put R_d=φ(d)/d. For every 0<u<v<1,

    lim log P(G=1, R∈[u,v])/log log H
      = lim log P(R_d∈[u,v])/log log H
      = lim log P(R_d≤v)/log log H = v−1.                              (1)

The analogous lower-tail event G=1,R≤v has the same limit by inclusion. Endpoint conventions do not affect these limits. In particular R_d→1 in probability; R_G=φ(G)/G differs from R by a quantity tending to zero in probability. The estimate describes intervals fixed before taking H→∞. It gives no upper bound of order o(1/H) on moving windows and does not resolve finite positive derivatives.

## Uniform cost of an early set of roots

Let L=log log H and Y=L². For the log decrement T=Σ_{Y<p≤H}Bₚ log(p/(p−1)), log E exp(YT)≪Y Σ_{p>Y}1/p²≪1, since Y log(p/(p−1)) is bounded throughout the sum. Thus P(T>ε)≪exp(−εY). Fix ε>0 small with w=ve^ε<1. On R_d≤v and T≤ε the early root set has Euler product at most w. If 2 is such a root, every larger mark is absent and this case has probability O(1/log H), sufficient for (1). Otherwise all its primes are odd and belong to the early marked set. There is a subset S of them with

    δ(S)=∏_{s∈S}(1−1/(s−1))≤w,      Σ_{s∈S}1/(s−1)≤−log(w/2).

Indeed δ for the full set is no greater than its Euler product. Multiply successive factors until first crossing w; each factor is at least 1/2. Any such S of roots forbids all later marks on primes congruent to 1 modulo any s∈S.

Here is the uniform harmonic cost for arbitrary such S⊂[3,Y]. Fix η∈(0,1) and let Z=exp((log H)^η). We use primes Z<p≤H only. For a fixed positive integer K and squarefree modulus D which is a product of at most K elements of S, Siegel–Walfisz and partial summation give

    Σ_{Z<p≤H, p≡1 mod D}1/p = ((1−η)L)/φ(D) + o(Y^(−K)).

This is uniform for D≤Y^K as H→∞. For instance, apply the usual estimate for θ(z;D,1) with error O_A(z exp(−c_A√log z)), valid for D≤(log z)^A, throughout Z≤z≤H and integrate against 1/(z log z). With Z as chosen the integrated error decays faster than every power of Y. Use the same formula for the trivial class D=1 if needed.

Bonferroni with an even truncation order K gives a lower bound for the union of the forbidden classes. The main normalized sum is the corresponding partial inclusion-exclusion for independent events of probabilities 1/(s−1). Its difference from 1−δ(S) is at most (Σ 1/(s−1))^(K+1)/(K+1)!. Choose K large depending on ε,v so this is below ε. At most O_K(Y^K) error terms occur. Consequently, uniformly in S, independent absence of those late marks has probability at most

    exp{−(1−η)(1−w−ε)L+o(L)}.

The actual roots depend on future marks. Conditional on the early marks, union bound over all their subsets satisfying the two constraints; the cost before averaging is at most 2^ω(m_Y). Its expectation is ∏_{p≤Y}(1+1/p)≪log Y=exp(o(L)). Independence of the tested primes past Z justifies that union bound. The excluded log-tail event and the possible root 2 give smaller bounds as well. Let H→∞, then η,ε↓0, to deduce the limsup v−1 for P(R_d≤v).

## Matching lower bound with no cancelled factors

Fix a large M and any v'∈(u,v). There are finite sets S of primes larger than M, without any s|p−1 among distinct members, with R_S=∏(1−1/s) arbitrarily close to v' from above. One proof uses the divergent cyclic prime supply in 18458fb14fa81f467a01dcb57fab314a21fe13d3, beginning beyond M. Greedily use its primes when the new product is strictly above v'. There are infinitely many rejections because its prime harmonic sum diverges; the current product is within 1/p of v' at a rejection p. Fix such a finite S with u<R_S<v. Then

    δ(S)=R_S ∏_{s∈S}(1−1/(s−1)²).

This second product is at least 1−O(1/M), uniformly over S, by the convergent square sum. First choose v' arbitrarily close to v and M arbitrarily large so δ(S) can be taken arbitrarily close to v from below.

Require exactly S to be selected through Y. For sufficiently large H this costs ∏_{p≤Y}(1−1/p) ∏_{s∈S}1/(s−1) ≍_S 1/log Y. For primes Y<p≤H require no selection in any of the forbidden classes 1 mod s, s∈S. With S now fixed, the prime number theorem in the finitely many reduced progressions and partial summation show that the probability of this avoidance is exp{−(1−δ(S)+o(1))L}; the correction from squares of reciprocal primes is negligible.

Conditioning on these two requirements leaves all other bits independent with their original probabilities. The chance of a pair of remaining selected primes Y<q<p≤H with q|p−1 is o(1). Indeed Brun–Titchmarsh in the progression 1 modulo q and partial summation give Σ_{q<p≤H, p≡1 mod q}1/p ≪ (1+log log(3H))/(q−1), uniformly for odd q≥3. For odd q there is no prime strictly between q and 2q in that class. Above 2q integrate 2z/(φ(q)log(z/q)), which yields the stated bound including a constant at the lower end. Multiply by 1/q and sum over q>Y to get O(L/Y). No late prime can divide any s−1, and the opposite orientation was excluded. The conditional expected logarithmic loss from remaining primes is O(1/Y); since u<R_S<v, the product remains in (u,v) with conditional probability 1−o(1). Thus with the asserted probability it has G=1 and R_d=R∈(u,v). Let δ(S) approach v to complete (1).

For background on uniform integer sampling, classical cyclic numbers n≤x have asymptotic count e^(−γ)x/log log log x; see P. Pollack, Numbers which are orders only of cyclic groups, Proc. Amer. Math. Soc. 150 (2022), https://doi.org/10.1090/proc/15658. Formula (1) uses independent prime selection through H and specifies a macroscopic range for the uncancelled Euler ratio.