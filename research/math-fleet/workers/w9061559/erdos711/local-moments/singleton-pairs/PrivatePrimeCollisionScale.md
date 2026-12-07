# The actual critical scale of two-row obstructions among all integer periods

Let X be uniform modulo lcm(1,...,n). In (X,X+H] consider the rows of multiples of the positive integers d≤n. Let W₂ be the first H by which every subfamily of at most two rows has a system of distinct representatives. The following theorem concerns actual occurrence in a random shift; many dependent pairs can witness a single occurrence.

Put B=(n²/log n)^(1/3). For H=2n−floor(tB) with fixed t>0 and C the number of two-row Hall obstructions, define

    I(η) = ∫₀^η [log((1−u)/(1−η))]² du
         = log²(1/(1−η)) − 2 log(1/(1−η)) + 2η,
    κ = I(3/13)/(24ζ(2)) = 0.00014298799738... .

Then

    1−exp(−κ t³) ≤ liminf P(C>0)
                   ≤ limsup P(C>0) ≤ min(1,t³/(6π²)).

Consequently the separation 2n−W₂ has critical scale B: at s=o(B) a two-row obstruction at H=2n−s has probability tending to zero, and for B=o(s) and s=o(n) the probability tends to one. Every fixed interior quantile of the separation is of order B. The same obstructions give a lower bound on the matching time for the full family. Additional Hall obstructions and exceptional shifts remain possible.

The upper probability bound follows from the full-family first moment in IntegerSingletonPairs.md. The lower bound uses a subfamily with a private large prime for each row. Inside that subfamily the *number* of collisions has a Poisson limit. No Poisson law for the entire set of integer periods is assumed.

## Conditioning on the small factors

Fix 0<η<3/13, G=floor(n^η), s=floor(tB), H=2n−s. Select all periods d=gp in (H/2,n], where g≤G and p is prime. For large n, p≥(n−s/2)/G>s and p>G. The same prime cannot divide two different selected periods, since their nonzero difference would be at least p>s/2. Also a row cannot have two prime factorizations of this specified form: its large prime factor exceeds G. Condition on X modulo L₀=lcm(1,...,G). Its residues modulo the selected large primes remain independent and uniform by the Chinese remainder theorem. This holds for X sampled uniformly from the specified full period, which is divisible by L₀ and each of the pairwise coprime private primes.

For d=gp a singleton at relative position y is possible exactly when H−d<y≤d and g|X+y. Each such position has conditional probability 1/p and the events for this row are mutually exclusive. Indeed their y values differ by multiples of g and less than d, so require different residues of X modulo p. All row-site allocations, including the option of no singleton, are independent across the selected rows.

For two distinct selected rows d=gp, e=hq with d<e, the number of shared candidate positions is w_d/lcm(g,h)+O(1), w_d=2d−H. Their conditional collision probability is this count divided by pq. Unconditionally the exact probability is w_d gcd(g,h)/(de). The latter uses the fact that the large primes divide no other selected cofactor or row. In what follows every conditional error is uniform in the initially fixed small-factor residues.

## Mean of the selected collision count

The uniform prime number theorem in short intervals of Guth and Maynard applies here because (2/3−η)/(1−η)>17/30. More explicitly, for every fixed ε>0 and εs≤v≤s, uniformly for g≤G the number of selected rows with this cofactor and d>n−v/2 is

    (1+o(1)) v/(2g log(n/g)).

Here v/(2g) exceeds (n/g)^(17/30+δ) for a fixed δ>0 once n is large. Inclusion of a single endpoint changes the count by at most one. The number of rows in the whole band with a given cofactor is O(s/(g log n)).

Use the layers w_d≥j, j=1,...,s, as in the companion first-moment proof. Write v=s−j so each layer consists of d≥n−v/2. In an unordered pair impose 1/2 of the ordered count and discard the diagonal. Replacing de by n² has relative error O(s/n). The removed diagonal in the weighted, divided sum is O(s²G/(n² log n))=o(1), since a diagonal row contributes only g to the small-factor gcd weight. The layer counts above and summation of v² give

    E C_selected = (1+o(1)) · (s³/(24n²)) T_G + o(1),
    T_G = Σ_{g,h≤G} gcd(g,h)/(gh log(n/g) log(n/h)).

For a fixed ε use the uniform asymptotic on v≥εs. The smaller layers are bounded by their numbers at v=εs, giving at most O(ε³) times the leading scale, and then let ε decrease. Nonnegative summands make this truncation uniform.

Expanding the gcd as the sum of φ(k) over common divisors gives

    T_G = Σ_{k≤G} φ(k)/k² · ( Σ_{a≤G/k} 1/(a log(n/(ka))) )².

The inner sum is log(log(n/k)/log(n/G))+O(1/log n) uniformly by integral comparison. Using Σ_{k≤K} φ(k)/k²=log K/ζ(2)+O(1) and partial summation on the logarithmic scale k=n^u proves

    T_G/log n → I(η)/ζ(2).

The elementary totient estimate follows by summing φ(k)/k=Σ_{j|k} μ(j)/j. Also Σ_selected 1/p ≪ sG/(n log n), so replacing every conditional pair probability by its unconditional mean costs O(s²G²/(n² log² n))=o(1) in total. Thus, uniformly in the conditioning, the sum of the pair probabilities tends to λ_η=t³ I(η)/(24ζ(2)).

## Independent row coordinates and overlapping pairs

Index candidate collision events by unordered pairs of selected rows. Given the small-factor residues, two collections using disjoint sets of rows are independent. Use the dependency graph in which two pairs are neighbors when they share a row (including an event's own index in its neighborhood).

For a fixed row gp the sum of the probabilities of its incident pairs is at most a constant times

    (s²/(n²log n)) Σ_{h≤G} gcd(g,h)/h  +  s g G/(n² log n).

To obtain this inequality use the upper bound (s/lcm(g,h)+1)/(pq), the full-band prime count for h, and p ≍ n/g, q ≍ n/h. Both terms are o(1) uniformly, even with the coarse estimate Σ gcd(g,h)/h ≤ G(1+log G). Since the total first moment is bounded, the sum b₁ of products of probabilities over neighboring pairs of events is o(1).

Two different events sharing a row force all three row singletons to occupy the same y. For three private primes p,q,r and their cofactors g,h,k the joint probability is at most

    (s/lcm(g,h,k)+1)/(pqr).

Sum over all three rows, using the full-band count for each cofactor. This gives

    b₂ ≪ s⁴/(n³log³ n) · Σ_{g,h,k≤G} 1/lcm(g,h,k)
            + s³G³/(n³ log³ n) = o(1).

For the displayed bound on the sum, assign each prime-power level in g,h,k to the nonempty subset of coordinates containing that level. The seven products assigned to these subsets multiply to lcm(g,h,k). Each is ≤G, and their seven values reconstruct the triple. Thus the sum is at most (Σ_{a≤G}1/a)^7. In the b₂ estimate the two powers of n left over are at most n^(−1/3+o(1)) and n^(3η−1+o(1)). The conditional independence gives b₃=0.

The dependency-graph Poisson approximation of Arratia, Goldstein and Gordon now yields convergence in total variation to Poisson(λ_η), uniformly over the conditioned residues. Averaging over those residues preserves the limit. An obstruction in this subfamily is an actual obstruction for all n rows. Letting η increase to 3/13 proves the stated bound. For s/B→∞, monotonicity allows comparison to each fixed tB first, followed by t→∞. For H≥n deleting slots cannot unblock a singleton collision.

## Exact finite comparison

The companion program independently checks the conditional construction against all 570,570 shifts in five finite test instances (some periods repeat across different instances). For each conditioned residue it compares two integer outputs: the total collision count and the number of shifts with no collision. The direct method enumerates multiples by period; the conditional method allocates private prime residues and keeps track of occupied sites. Four larger examples report exact-formula means evaluated in floating point. Run `node check_private_prime_pairs.js` to reproduce the receipt.

The short-interval input is [Guth and Maynard, New large value estimates for Dirichlet polynomials](https://annals.math.princeton.edu/2026/203-2/p06), Corollary 1.3 in the [preprint](https://arxiv.org/abs/2405.20552). The Poisson input is Theorem 1 of [Arratia, Goldstein and Gordon, Two Moments Suffice for Poisson Approximations](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf). These references provide general inputs. The selected-row calculation and its application to Erdős 711 are derived above. This is a written, independently reviewed proof, with finite arithmetic checks and no claimed Lean verdict.
