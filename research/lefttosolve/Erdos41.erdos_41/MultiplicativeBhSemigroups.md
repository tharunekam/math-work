# Multiplicatively closed Bₕ sets of prescribed finite or infinite rank

Fix an integer h≥2. If Γ is a finitely generated subgroup of the positive real numbers, then Γ^M={g^M:g∈Γ} is an additive Bₕ set for **every sufficiently large integer M**. In particular, for any r distinct primes p₁,…,p_r, all sufficiently high simultaneous powers generate an integer multiplicative semigroup that is Bₕ and grows as a positive constant times (log X)^r. This attains every finite-rank growth exponent in ApproximateHomothetyGeneration.md.

There are also multiplicatively closed integer Bₕ sets of **infinite** multiplicative rank. These can have counting function growing faster than every fixed power of log X but eventually below any prescribed function F(X) satisfying F(X)/(1+log X)^k→∞ for every fixed k. These examples leave the unrestricted positive lower h-root density question open.

## Finitely many forbidden ratios

Call a signed relation a vanishing sum of at most 2h occurrences of elements of Γ, with signs ±1, after canceling identical terms of opposite signs. Only nonempty relations with disjoint positive and negative supports matter. Choose a minimal vanishing subsum of any such relation. Divide it by one of its signed terms and move that term to the other side. The resulting equation is

    ε₁x₁ + … + ε_tx_t = 1,   x_i∈Γ,   t≤2h−1.

No nonempty proper subsum of the left side vanishes, by minimality. For each possible t and signs ε_i, the finite-rank multiplicative-group theorem of Evertse, Schlickewei and Schmidt gives finitely many such solution tuples in Γ^t. The case t=1 is elementary. There are finitely many choices of t and signs, hence only finitely many normalized tuples, and only finitely many normalized nonunit entries. Every nontrivial minimal relation with disjoint supports has at least one entry different from 1: otherwise, before normalization, every term on both sides had the same value, violating disjointness.

The finitely generated positive group Γ is free abelian of finite rank. In a fixed integer basis every element of Γ^M has all coordinates divisible by M. Choose M larger than every coordinate magnitude among all the nonunit entries just described. No minimal nontrivial relation can then lie in Γ^M. In fact Γ^M has no nontrivial disjoint-support signed relation of *any* length through 2h, which implies additive Bₕ uniqueness, including repeated summands.

For the theorem used here see J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, “Linear equations in variables which Lie in a multiplicative group,” Annals of Mathematics 155 (2002), 807–836, https://doi.org/10.2307/3062133.

## Adjoining generators while keeping every old point

Suppose Γ₀ is a finitely generated subgroup of the positive rationals with no nonempty disjoint-support signed relation of at most 2h terms. Choose a new prime p absent from all prime factorizations of a generating set. In the group Γ₁=Γ₀×⟨p⟩ consider the finitely many normalized minimal solutions above. Each p-valuation is an ordinary integer. Choose M larger than every absolute value of their nonzero p-valuations.

The subgroup Γ'=Γ₀×⟨p^M⟩ still has no forbidden relation. If such a minimal relation existed, every normalized ratio in it would have p-valuation divisible by M. The choice of M forces all these valuations to vanish. The normalized ratios therefore lie in Γ₀; dividing out the common original element exhibits a forbidden relation entirely within Γ₀, a contradiction. This preserves all the previously chosen generators. Any sufficiently large M works, including choices subject to an additional lower bound.

Start with the trivial group and repeat for a sequence of distinct primes. The increasing union has no forbidden finite relation, since any one would use finitely many generators. Restricting to the nonnegative powers gives an integer multiplicative semigroup A that is Bₕ. Fundamental factorization makes the chosen generators multiplicatively independent.

## Counting the resulting integers

For r fixed positive generators g_i=p_i^(M_i), the exponent vectors of products through X are the lattice points in the simplex Σ n_i log g_i≤log X, n_i≥0. Comparing its volume with the unit cubes anchored at those points gives

    # products ≤X  ~  (log X)^r / (r! ∏_(i≤r) log g_i).

The lower bound follows because the simplex lies in that union of unit cubes; the upper follows by increasing its logarithmic cutoff by Σ log g_i. Unique prime factorization identifies lattice vectors with distinct products.

The infinite semigroup contains every fixed finite stage. Choosing r larger than any prescribed d proves A(X)/(log X)^d→∞. To impose the given upper envelope F, choose stage i's M_i so large that the generators g_i increase and for all X≥g_i we have (1+log₂ X)^i≤F(X). This is possible by the growth assumption on F and the freedom to enlarge M_i. For g_i≤X<g_(i+1), only the first i generators occur and each exponent is at most log₂ X. Hence A(X)≤F(X) eventually. One may, for instance, choose F(X)=exp(sqrt(log X)) to obtain A(X)=X^o(1).

These are existence arguments. The cited finiteness theorem bounds the number of nondegenerate solutions; the proof here does not compute an explicit numerical height bound on their ratio coordinates and does not assert any particular small prime powers form a Bₕ semigroup.
