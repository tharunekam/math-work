# Polynomial-height Bose grafts with persistent Fourier feedback

For every real γ>5 there is an increasing integer B₃ sequence with a_n comparable to n^γ which satisfies both coefficient-two feedback estimates in [SparseNextRankFeedback.md](SparseNextRankFeedback.md), including the uniform deficit >1/80 and logarithmic-average deficit >7/90 for the payoff |z|⁶ exp(−|z|²/1024). The result here is the polynomial height together with the full retained-block asymptotics. A variant described in [MaximalFourierPhaseDimension.md](MaximalFourierPhaseDimension.md) attains the exact Hausdorff dimension of the near-perfect phase set. The two variants use different growth schedules.

## Simultaneous modular collision sieve

Use the M-site Bose–Chowla block B in Z/L, L=M³−1, from the feedback proof. Its sites are discrete logarithms of ξ+t with t∈F_M and ξ of degree three. For every nonzero frequency h mod L, the complete character sum satisfies |F_B(h/L)|≤2√M. Katz's theorem applies to every nonprincipal multiplicative character of F_{M³} and every degree-three generator of the field extension. Unit multiplication of the cyclic block preserves the same estimate. In particular all unit images are equidistributed on [0,1] after scaling integer representatives by L.

Reference: N. Katz, “An Estimate for Character Sums,” J. Amer. Math. Soc. 2 (1989), Theorem 1, pp. 197–200. [Primary text](https://web.math.princeton.edu/~nmk/old/estcharsums.pdf), [DOI](https://doi.org/10.1090/S0894-0347-1989-0965007-8).

At stage j put M=4^j. The old stages i<j consist of (possibly thinned) subsets of translated copies of w_i times integer representatives of u_i B_i, where u_i is a unit modulo L_i=M_i³−1, M_i=4^i, and w_i is prime. When selecting w_i require that it does not divide any L_l for i<l≤2i. At stage j the disallowed future product has logarithm O(j²); forbidding its prime factors removes only polynomially many candidates in j. Thus every recent i≥j/2 has gcd(w_i,L)=1; all earlier stages together contain O(√M) sites.

For every divisor g of L, let A be the old integer row. We claim that the number Q_g of ordered quadruples of A with a+b−c−d divisible by g is

Q_g ≪ M⁴/g + M³ log² M.

For a full old block C with size m and native period l=m³−1, Dirichlet completion on the l-grid gives
|F_C(t)| ≪ √m log(2l) + m min(1,1/(l||t||)).
Here F_C uses native representatives before the outer dilation; the second term is interpreted as m at the origin. Indeed its interpolating Dirichlet kernel D_l(t−h/l)/l has absolute sum O(log(2l)) over h mod l and the principal mode has coefficient m. On any grid k/g,
g^(-1) Σ_k min(1,1/(l||k/g||))² ≪ 1/g+1/l,
by splitting at distance 1/l and summing inverse squares. The grid L² norm of a recent block after outer dilation therefore is O(m/√g+√m log(2m)). The dilation permutes the grid. Removing sites can only lower the square of this norm since it counts equal ordered residues modulo g. For early blocks use their total cardinality O(√M). Minkowski and the geometric size schedule give ||F_A(k/g)||₂ ≪ M/√g+√M log M, with probability normalization on k. Multiplying its square by the squared supremum |A|² bounds the fourth moment, which is Q_g.

Set W=M^(γ−3). Select candidate primes w∈[W,2W] after discarding both the future factors above and any prime dividing a nonzero old site difference. Inductively assume old heights are O(M^γ). Each nonzero old difference has O_γ(1) prime divisors in this interval and there are O(M²) such differences. The prime number theorem supplies ≫W/log W surviving candidates since γ>5.

Take a random unit u mod L. For a fixed nonzero residue v with gcd(v,L)=g, the probability that v belongs to the directed nonzero difference set u(B−B) is at most

p_g ≤ min(1,M^o(1)(M^(−1)+g/M²)).

In fact the orbit has φ(L/g) elements. Differences in this orbit before rotation come from pairs with equal residues modulo g. By Parseval on the g-grid, their number is at most M²/g+4M; the grid is a subgroup of the native L-grid and all nonzero coefficients have magnitude at most 2√M. Use 1/φ(h) ≤ h^(−1)M^o(1) uniformly for h|L. The elementary uniform factor M^o(1) also bounds the divisor count of L.

For fixed w, a potentially forbidden new pair corresponds to a positive nonzero old pair-sum discrepancy d=a+b−c−d′ divisible by w, with the positive integer d/w<L and a directed gap d/w in the new native representatives after rotation u. Necessity of the modular condition above bounds the probability. Each integer old discrepancy d has O_γ(1) candidate prime divisors w, and g=gcd(d/w,L) divides d. Summed over all w and old ordered discrepancy records, the expected number of matches is at most O_γ(1)Σ_{g|L} Q_g p_g = M^(3+o(1)). For g≤M use p_g≤M^(−1+o(1)); for M<g≤M² use p_g≤gM^(−2+o(1)); for g>M² use p_g≤1. Each summand is M^(3+o(1)). Every fixed positive integer gap corresponds to at most one donor pair by the Sidon property. Averaging yields a candidate w and a unit u with at most M^(6−γ+o(1)) bad pairs. This is o(M), including when the exponent is negative (then there are no bad pairs).

Delete one endpoint of each such pair. Write V for the old height, choose T=4(V+wL+1), and use fresh sites T+w b for the retained representatives. The number of fresh sites in any triple equality is determined by the disjoint marker intervals. With one fresh site on each side, every nontrivial possibility was deleted. With two, reduction modulo w and the excluded old site gaps identify the old term; the new pair is then unique. The unmixed cases follow from the individual B₃ properties. The stage height is between 4wL and 4V+5wL+4, hence comparable to M^γ by induction since M changes by 4. All its ranks are comparable to M. Stage counts are M−o(M), and macroscopic partial prefixes of every retained native block retain their uniform distribution. These are exactly the hypotheses used by the Fejér estimate and harmonic deficit calculation.

The finite validator enumerates genuine binary extension fields for M=4,16,64, checks modular B₃, every divisor's modular collision budget, divisibility exclusions, and all ordinary triples after three grafts. The unthinned selected 84-site test has 102,340 different triple sums. Other tested candidate multipliers produced 29 deleted endpoints in total. This finite exercise verifies the discrete implementation; the asymptotic estimates above are mathematical arguments.

[Native verifier](verify_polynomial_bose_graft.js) · [Finite receipt](receipts/polynomial-bose-graft.json) · [Feedback scalar verifier](verify_sparse_bose_feedback.py).
