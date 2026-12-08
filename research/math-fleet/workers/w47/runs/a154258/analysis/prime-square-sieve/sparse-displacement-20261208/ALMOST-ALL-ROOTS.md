# Almost every prime-square root has a simultaneous polylogarithmic displacement obstruction

This strengthens the earlier sparse progression obstruction (66696f81, 752be267) in a different direction: relative density one among prime roots, rather than a selected subsequence. It concerns the actual H2 of reduction #220573, not the completed squarefree models. No assertion of nonrepresentation outside the specified window is made.

## Theorem

Fix any A>0 and any epsilon in (0,1). For all sufficiently large X, at most
O_{A,epsilon}(X/(log X)^(2-epsilon))
prime roots X<m<=2X have an eligible input offset u=F_i+F_j^2 <= (log m)^A (i,j>=2, at least one Fibonacci term odd) with an eligible odd prime representation of m^2+u whose prime p satisfies |p-m^2| <= (log m)^A.

Consequently, for a relative-density-one set of prime roots in every expanding dyadic interval, ALL such eligible offsets simultaneously have no prime witness in that window. The same holds for relative natural density among prime roots by dyadic summation. In particular this covers u=2. The H2 hypotheses hold at all sufficiently large roots since u<=2m and m^2+u>450. This is a negative theorem about a restricted witness search, not a disproof of H2 or of the parent.

## 1. Uniform two-polynomial upper bound

Put L=log X. Fix any C>0 and a signed integer d with |d|<=C L^A. Consider integers X<m<=2X for which both m and m^2-d are prime. If d is a nonnegative square, including zero, the second expression factors nontrivially for large X. Otherwise let chi be the nonprincipal primitive quadratic character associated with the squarefree part of d (fundamental discriminant absolute value <=4|d|). At odd primes ell not dividing d, the number of solutions to x^2=d mod ell is 1+chi(ell).

Let 0<alpha<beta<1, w=exp(L^alpha), z=exp(L^beta). For primes ell<=w forbid the residue zero only, and for w<ell<=z forbid zero and all square roots of d. For sufficiently large X we have w>|d|, so those latter roots are disjoint from zero. Let nu(ell) be the number of forbidden residues: it is 1 for ell<=w and 2+chi(ell) otherwise. Every counted m avoids these residues because both primes exceed z. CRT gives exactly nu(q)=product_{ell|q}nu(ell) forbidden-event intersections modulo each squarefree q made of sieve primes. Their counts on (X,2X] are X nu(q)/q + O(nu(q)), uniformly including the endpoints.

We use the standard Siegel-Walfisz theorem in its prime-counting form: for every fixed M,N, uniformly for q <= (log t)^M and a coprime to q,
pi(t;q,a) = li(t)/phi(q) + O_{M,N}(t/(log t)^N).
See H. Davenport, Multiplicative Number Theory, ch. 22, and the formulation in K. Kedlaya, Analytic Number Theory, Theorem 11.5, https://kskedlaya.org/ant/chapter-11.html. We only invoke this in its classical polylogarithmic conductor range. Constants may be ineffective.

For t>=w, the character conductor q_chi<=4C L^A <= (log t)^M for a fixed M>A/alpha. Summing the prime-counting estimate against chi over reduced classes cancels the main term and costs at most q_chi times the uniform error. For any fixed N' we thus obtain
|sum_{ell<=t} chi(ell)| <<_{A,C,alpha,N'} t/(log t)^N'
throughout t>=w, by taking N>N'+M. Partial summation yields
sum_{w<ell<=z} chi(ell)/ell = O(1)
uniformly (indeed o(1)), since the endpoint terms and the integral of 1/(t(log t)^N') from w to infinity are bounded for N'>1.

By Mertens' prime harmonic sum, the sum mu of nu(ell)/ell over ell<=z equals
(2 beta-alpha) log L + O_{A,C,alpha,beta}(1).
The product of 1-nu(ell)/ell is at most exp(-mu) << L^(-2 beta+alpha).

For completeness, the sieve upper bound needs no deep sieve theorem. For each m let k(m) count the forbidden events. Inclusion-exclusion truncated at an even integer K gives an upper bound for 1_{k(m)=0}: for k>0 the alternating binomial sum is binom(k-1,K)>=0 (zero if K>=k). Sum over m and use the CRT intersection count above. Writing e_j for the elementary symmetric polynomials in the numbers nu(ell)/ell, the upper bound is
X sum_{j=0}^K (-1)^j e_j + O(sum_{j=0}^K binom(pi(z),j) 3^j).
The truncated main term differs from the full product by at most sum_{j>K} e_j <= sum_{j>K} mu^j/j!. Choose K to be the least even integer >=100 log L. Since mu<=3 log L+O(1), the tail is O(L^-10), by j! >= (j/e)^j and the geometric bound on successive terms. The CRT error is <=(K+1)(1+3z)^K=X^{o(1)} because beta<1. Thus
# {X<m<=2X: m and m^2-d both prime} << X/L^(2 beta-alpha)
uniformly for all signed d in the specified range. Choosing beta=1-delta/4 and alpha=delta/4 proves the uniform bound O_{A,C,delta}(X/L^(2-delta)) for any 0<delta<1.

## 2. Union over the entire local Fibonacci menu

For m<=2X we have (log m)^A<=B=(log(2X))^A. An eligible prime representation has p=m^2+u-h, h=F_s+F_t^2, and |p-m^2|<=B forces h<=2B. Thus d=h-u lies in [-B,B]. The elementary growth F_(k+2)>=2 F_k for k>=2 implies the number of distinct shifts h<=2B is O_A((log log X)^2); the same applies to original offsets u<=B. Therefore the entire signed difference set has cardinality O_A((log log X)^4). All parity restrictions can be ignored in the upper bound; retaining them only decreases the set. Apply the uniform bound from section 1 to every signed d with delta=epsilon/2 and sum. Since (log log X)^4=O_epsilon(L^(epsilon/2)), the asserted exception bound follows.

The prime number theorem gives pi(2X)-pi(X) asymptotic to X/log X, so the exceptional fraction is O_{A,epsilon}(L^(-1+epsilon)) -> 0. For relative natural density, partition (sqrt X,X] into dyadic intervals; their logarithms are comparable to log X and their lengths sum to O(X). The smaller primes contribute O(sqrt X). This gives the same asymptotic zero fraction.

This proof uses a uniform upper bound only, not a conjecture about prime values of quadratics, a heuristic independence assumption, or a lower-bound sieve. It does not establish the existence of any prime beyond the excluded radius. The earlier Linnik result has larger individual radii on a sparse subsequence; the new statement has the stronger quantifier over almost all prime roots for every fixed polylogarithmic radius. No new Lean acceptance or filing is claimed.
