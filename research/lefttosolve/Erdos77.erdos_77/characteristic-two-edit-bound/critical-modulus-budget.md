# Precision budgets on actual maximum-order Ramsey graphs

Let G be a (k,k)-avoider. For any integer m≥2 write r_m for the smallest rational rank of an integer matrix congruent modulo m to the prescribed adjacency on every ordered off-diagonal entry. Its diagonal is arbitrary. Symmetric integral witnesses always attain this minimum, by choosing the diagonal residues of an optimum and applying the symmetric lifting theorem. In this note the subscript is the modulus, so r_(2^h) corresponds to r_h in the [first-moment precision transition](ramsey-precision-transition.md).

**All admissible moduli at a fixed linear rank form one bounded divisor lattice.** Fix any a>0, suppose |G|≥2^(a k), and let u→∞ with u=O(k). For all sufficiently large k there is one positive integer M_u such that, for every m≥2,
$$ r_m(G)\le u\quad\Longleftrightarrow\quad m\mid M_u. $$
There is a single symmetric integer rank-at-most-u fit simultaneously at all those moduli (when M_u=1, the congruence is vacuous and zero suffices). Moreover
$$ M_u\le (\sqrt e/2+o(1))\sqrt{u\ln u}. $$
The rank-r matrix for one candidate modulus need not initially be the one for any other. This bound nevertheless applies to the product of their largest prime-power precisions.

**Growth with a specified modulus.** As k→∞, for 1≪m=o(k),
$$ r_m(G)\ge (2/e-o(1))\frac{m^2}{\ln m}. $$
At m=k the lower bound is Ω_a(k²/ln k). For m≥k^{1+ε} it is Ω_{a,ε}(k²). These bounds apply in particular to powers of two, and to every actual maximum-order graph |G|=R(k,k)−1 by Erdős's first-moment lower bound. In particular an O(k) rank budget cannot lift binary off-diagonal entries at arbitrarily high 2-adic precision on a critical graph.

**Robustness.** On any such actual critical graph on N vertices, fix u=O(k), u→∞, and σ>0. If m²≥(e/4+σ)u ln u, then any rank-at-most-u integer matrix, with arbitrary entries and diagonal, has N^{2−o(1)} erroneous unordered pairs modulo m, where failure in either orientation counts. Its error graph has a matching of (1−o(1))N/2 edges. This substantially changes what O(k)-rank fitting can achieve even at a single growing power of two. The statement is a lower bound on the error count, not a positive-density bound.

## A genuinely off-diagonal minor

[The W16 characteristic budget](https://github.com/tharunekam/math-work/pull/501) constructs a nonsingular disjoint Boolean minor of order c k² from any (k,k)-avoider of order ≥2^(k/3). It uses Sudakov and Tomon, *Matrix discrepancy and the log-rank conjecture* ([DOI](https://doi.org/10.1007/s10107-024-02117-9)), and a bounded-depth tree of monochromatic bipartite rectangles. Here is the constant adjustment needed for the general a>0.

Choose a fixed B so large that R(k,ceil(k/B))≤2^(a k/3) for all large k: the standard binomial bound has exponent tending to zero with 1/B. Fix an integer depth L with 2^{L/2}≥B. If every disjoint rectangle had real rank below c_a k², balanced bisection and the Sudakov–Tomon rectangle guarantee two monochromatically joined child sets each retaining at least one third times 2^(−C sqrt(c_a) k) of the parent's order. Choose c_a small enough that at depth L the leaf order is at least 2^(a k/2). Each leaf then contains both a clique and an independent set of size ceil(k/B), because G avoids k of each color. Monochromatic sibling joins give the clique/independence product at least 2^L on the leaf index graph. One of the two colors joins at least B leaves into a homogeneous set. Their internal sets give k vertices of one color, a contradiction. Thus the maximum disjoint real rank is at least c_a k². Each smaller positive order s≤c_a k² has a nonsingular 0/1 minor D_s inside that rectangle, using rows and columns with no common vertex.

## The determinant and the Chinese remainder theorem

If r_m(G)≤u<s, choose such a lift C and restrict to the minor. In the determinant expansion of D_s=C_sub+mE by multilinearity in its columns, every term using more than u columns from C_sub vanishes. Consequently m^{s−u} divides the nonzero det D_s. This is the classical determinant-rank divisibility argument used at primes by R. M. Wilson; the [Lee–Viola account, Claim 3.3](https://theoryofcomputing.org/articles/v013a016/) and the previous W16 note supply the attribution. Equivalently use a unimodular null-column change of basis for C_sub. Border the 0/1 matrix to a sign matrix to obtain
$$ m^{s-u}\le |\det D_s|\le (s+1)^{(s+1)/2}/2^s. $$

For coprime moduli m,n, r_(mn)=max(r_m,r_n). The lower bound is restriction. In the other direction, factor the two symmetric integer witnesses through at most u=max(r_m,r_n) coordinates over the integers, using a basis of each column lattice. Combine their row/column factors entrywise by CRT to get an integer rank-at-most-u matrix meeting both residue constraints. Its diagonal and off-diagonal reductions give a symmetric residue matrix modulo mn (choose both original witnesses symmetric). The symmetric lifting theorem then supplies a symmetric witness at the same rank. It follows by prime-power decomposition that admissible moduli are closed under least common multiples and taking divisors. Since every admissible prime power divides the fixed nonzero determinant for s>u, only finitely many are possible. Their least common multiple M_u is admissible and has exactly the asserted divisor set.

Choose s=floor(u ln u). For u=O(k) this is eventually ≤c_a k². Applying the bordered bound to M_u itself gives
$$ \ln M_u\le\tfrac12(\ln u+\ln\ln u+1)-\ln 2+o(1). $$
For the pointwise modulus lower bound choose s=floor(4m²/e) when m=o(k). If r_m≥s the result is immediate; otherwise the same inequality gives r_m≥s−[(s+1)ln(s+1)/2−s ln2]/ln m=(2/e−o(1))m²/ln m. At m=k choose s=floor(c'k²) with c' small enough compared with c_a and 1; its bordered logarithmic bound is at most s(ln k−c'') for a positive c''. For m≥k^{1+ε} the loss in rank is at most (1+o(1))s/(1+ε).

Finally any clean vertex set for a rank-u integer matrix inherits an exact modulus-m fitting matrix of rank at most u. When m²≥(e/4+σ)u ln u, the order of every clean set is below 2^(a k) for **every fixed a>0** once k is large, using precisely the preceding fixed-a statement. Hence the independence number U of the error graph is 2^{o(k)}=N^{o(1)} at critical order. The standard independent-set second-moment inequality gives N²≤U(N+2e_wrong). The unmatched vertices of a maximal matching are independent, so every maximal matching has size at least (N−U)/2. This proves both robustness estimates. The underlying clean-set inequality is kernel-verified in [the now-merged critical graph rank packet](https://github.com/tharunekam/math-work/pull/477).

These are consequences for the true finite Ramsey thresholds. The real-rank rectangle argument is a published input. The modulus optimization, Chinese remainder assembly and combinatorial consequences above are paper proofs.
