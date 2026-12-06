# A rational-window estimate for any fixed number of marked primes

Let X be the independent Euler product with selection probability 1/p at p. Fix a nonattained rational x in (0,1), H=1/h tending to infinity, and a fixed positive integer k. A mark is a selected prime. For any fixed
    1/(2k+1) < a <= b < 1/(2k-1)
the probability of a hit |X-x|<=1/H together with at least k marks in [H^a,H^b] is O(H^(-1/2-delta)) for every
    0 < delta < min((k+1/2)a-1/2, 1/2-(k-1/2)b).
For k=1 the upper endpoint is 1. The same estimate holds for the truncated product up to Z<=H^A at any fixed A, counting only marks in the prefix. For example three selected primes in [H^0.15,H^0.19] yield every delta below min(0.025,0.025)=0.025.

More generally fix dyadic selected-prime sizes H^(beta_1),...,H^(beta_k) in decreasing order, with all exponents in a fixed compact subinterval of (0,1). Write S_j=beta_1+...+beta_j. For these dyads one may take any saving below the largest positive value of
    beta_j/2 - |S_j-1/2|.
The same assertion holds on any subset of the chosen dyads, placing its smallest exponent in the numerator. In particular a compact family of ordered profiles gives a uniform power gain if S_k+beta_k/2>1/2 and no profile in it satisfies both beta_j=beta_(j+1) and 2S_j+beta_j=1 for any j<k. One can use this even if the prime exponents span several of the intervals between odd reciprocals.

## Counting deleted labels

Use the rational window upper bound from the previous W28 estimate in rational-farey-rank-log-saving.md. At scale 1/U around the fixed nonattained rational, the probability of the retained ratio lying within C/U is O_(x,C,A,a)(U^(-1/2)). The estimate is uniform for prefixes with Z<=H^A because all selected U are bounded below by a fixed positive power of H.

Choose any j of the distinguished marks. Let U be the smallest chosen dyad size and W the product of the j dyad sizes. Delete the j primes from each hit; write u for the retained squarefree label. At a fixed cutoff the mass of a label is V(Z)/phi(u), and restoring the deleted primes multiplies it by their odds, at most C_j/W. We may drop the remaining selection and disjointness restrictions for an upper bound. At least one admissible ordered tuple accompanies every counted hit; allowing all orderings changes the bound by at most a fixed factorial in the tuple count.

Each ratio R_m=phi(m)/m of a deleted squarefree product m has reduced denominator at most 2^j W. Different squarefree products have different ratios. Indeed, cancel all common prime factors in their Euler products and take the largest prime P in the remaining symmetric difference. On cross-multiplication the side containing its denominator is divisible by P, and the other side has factors consisting of smaller primes or numbers q-1 with q<=P. None is divisible by P. This proves injectivity. Distinct such rationals are therefore separated by at least 1/(2^j W)^2. The hit forces R_u>=x/2 and |R_u-x|<=C_(x,j)/U for all large H. Once u is fixed, R_m is in an interval of length at most C_x/H. Consequently at most O_(x,j)(1+W^2/H) distinct products are admissible; each has at most j! orderings. Multiplying by the odds and the retained mass gives
    P(dyadic hit) <= C (W^(-1)+W/H) U^(-1/2).

For the first j descending sizes this is O(H^(-1/2-gamma_j)) where gamma_j=beta_j/2-|S_j-1/2|. When all k marks lie in [H^a,H^b], take j=k. Then S_k+beta_k/2>=(k+1/2)a and S_k-beta_k/2<=(k-1/2)b, with O(1/log H) errors at the dyadic endpoints. The at most O_k((log H)^k) dyadic choices are absorbed by any strictly smaller saving. For the full Euler product cut off at H^3. The expected change from later primes is bounded by sum_(p>H^3) 1/p^2=O(H^-3), so outside probability O(H^-2) the window is enlarged by at most 1/H. This proves the stated full-product estimate.

## When the leading dyads straddle one half

The closed intervals [S_j-beta_j/2,S_j+beta_j/2] cover from beta_1/2 up through S_k+beta_k/2: the gap between the left endpoint of interval j+1 and the right endpoint of interval j is (beta_(j+1)-beta_j)/2<=0. Both endpoint sequences are increasing. Since beta_1<1 and the final right endpoint exceeds 1/2, the point 1/2 is interior to at least one interval unless it is a shared endpoint where the exponents agree. Such an exceptional endpoint forces beta_j=beta_(j+1) and 2S_j+beta_j=1. Away from those hypersurfaces compactness supplies a uniform positive maximum of gamma_j. Other subsets can further improve the per-profile test.

These bounds address specified marked-prime events. They do not imply the o(1/H) bound that would exclude a positive derivative, or a power gain for every unrestricted Euler label.
