# A uniform infinite sieve for positive odd Sun residuals

Let F₀=0, F₁=1, F_(m+2)=F_(m+1)+F_m. A residual with fixed target n and indices s,t is the integer n−F_s−F_t². This note proves that every sufficiently large n has at least a constant times log n distinct positive odd residuals close to n that avoid every factor in a prescribed infinite set of primes. The conclusion asserts simultaneous avoidance of this specified infinite prime set.

## Infinite selection and its finite local factors

Choose any collection of distinct prime indices ℓ ≥7, and for each choose a nonempty set Bℓ of prime divisors of F_(2ℓ). Put wℓ=|Bℓ| and W(Y)=Σ_{ℓ≤Y} wℓ. Suppose W(exp x)=o(x) as x→∞. An unconditional example selects one prime divisor for each of infinitely many prime indices ℓ_i≥exp(i²). Different blocks have disjoint prime divisors because distinct indices give gcd(F_(2ℓ),F_(2h))=F₂=1.

Given fixed integers a,t≥0 and r, set s=a+12j and D(j)=r−F_s−F_t². For each ℓ let uℓ=uℓ(a,t,r) be the number of bad residues j modulo ℓ, meaning at least one b∈Bℓ divides D(j). The simultaneous local support proof in `INDEPENDENT-RANK-BLOCKS.md` shows

    0 ≤ uℓ ≤ 2wℓ < ℓ.

Indeed each prime b∈Bℓ has ℓ distinct pairs (F_s,F_(s+1)) mod b as j runs modulo ℓ. The period ℓ follows from Q^(4ℓ)=I modulo F_(2ℓ), for the Fibonacci matrix Q, and the rank divisibility ℓ|d whenever b|F_d excludes a repeat among fewer than ℓ steps. For a forbidden fixed first coordinate, Cassini leaves at most two choices for the next coordinate. Also none of 2,3,5,7 divides F_(2ℓ), so 11^wℓ≤F_(2ℓ)<3^ℓ<11^(ℓ/2). This proves the strict inequality in every occupied block. Finally injectivity into a space of b² pairs gives the height relation **ℓ≤b²**, without any estimate on the greatest prime divisor of F_(2ℓ).

The real series Σ wℓ/ℓ converges. On [2^m,2^(m+1)) the contribution is at most W(2^(m+1))/2^m, and W(2^(m+1))=o(m) by assumption. Consequently the exact local product

    A(a,t,r) = ∏ℓ (1−uℓ/ℓ)

converges and has a positive lower bound A₀=∏ℓ(1−2wℓ/ℓ) depending only on the chosen prime sets. Each factor of A₀ is strictly positive, and the convergence of the series makes the sum of the logarithms finite after removing finitely many initial terms.

## Uniform approximation by the local product

Fix C>0. Uniformly in 0≤a,t≤CX and |r|≤exp(CX), the number of 0≤j<X with b∤D(j) for every selected b is

    X A(a,t,r) + o_C(X).

Here X is a positive integer and the dependence of the error on the fixed prime sets is understood. In particular the error is uniform even when the target and squared index change with X.

For ℓ≤Y the Chinese remainder theorem gives exactly the fraction ∏_(ℓ≤Y)(1−uℓ/ℓ) in a full period P_Y=∏_(ℓ≤Y)ℓ. A finite interval of length X differs from that full-period density times X by at most P_Y, uniformly in the forbidden residue sets. Where D(j)≠0, the elementary estimate F_h≤2^h gives |D(j)|≤exp(C₁X), where C₁ depends only on C. If one of its selected prime divisors belongs to block ℓ, then ℓ≤b²≤exp(2C₁X). There is **at most one exact zero D(j)=0**, uniformly in a,t,r,X: the sequence F_(a+12j) is strictly increasing, since F_(m+2)=F_m+F_(m+1)>F_m for each m≥0.

For Y<ℓ≤exp(2C₁X), a block removes at most 2wℓ(X/ℓ+1) indices. Thus the proportion removed past Y is at most

    1/X + 2 Σ_(ℓ>Y) wℓ/ℓ + 2 W(exp(2C₁X))/X.

The finite product differs from A(a,t,r) by at most 2 Σ_(ℓ>Y)wℓ/ℓ. Hold Y fixed and let X grow. Both P_Y/X and W(exp(2C₁X))/X tend to zero. Then send Y to infinity. All estimates are uniform in the three varying inputs. The proof handles infinitely many selected primes directly; positivity of compatible finite densities alone would not suffice to deduce a natural density statement.

## Quantitative cubic-growth variant

Pick one prime divisor b_i per rank block, starting at prime index ℓ₁≥7, with independent choices and ℓ_(i+1)≥ℓ_i³. Then the number of survivors above is

    X A(a,t,r) + O_C(log(2X)).

To see this, first sieve only ℓ_i≤X. Inclusion–exclusion on the finite sets of at most two bad residue classes gives an absolute discrepancy at most ∏_(ℓ_i≤X)(1+u_i)≤3^k, where k counts these indices. In detail, for each subset of blocks and each choice of one bad residue in each member, CRT gives a single class modulo their product; its count in an interval of X consecutive integers differs from X divided by that product by at most one. Summing absolute errors proves the bound. Cubic growth implies 3^k≤3 log(X)/log(ℓ₁) when k>0. The first omitted rank exceeds X, and the cubic growth gives Σ_(ℓ_i>X) 1/ℓ_i≤2/X. The height cutoff permits only O_C(log(2X)) blocks up to exp(2C₁X). Each omitted block can remove at most 2(X/ℓ_i+1) indices, giving the claimed error. Exact zeros again cost at most one. The estimates remain valid for X below the first rank by increasing the constant.

## Every large integer has many positive odd surviving residuals

Let X=floor(log₂ n/24) for sufficiently large n. Fix any squared index t for which F_t²≤√n. Choose a∈{3,4} so that r−F_(a+12j)−F_t² is odd for r=n. Indeed F_s is even precisely for indices divisible by 3, and this property is constant along the chosen progression. Then for 0≤j<X, every residual lies in [n−17√n,n]. The crude bound F_(a+12j)≤2^(4+12X)≤16√n suffices. These residuals are strictly distinct and positive. The condition on t implies t=O(log n)=O(X), since F_(t+2)≥2F_t and hence F_t²≥2^(t−2) for t≥2. The parameters therefore satisfy the preceding uniform height hypotheses.

For **every** such t and n the exact survivor count is X A(a,t,n)+o(X), or X A(a,t,n)+O(log(2X)) for the cubic-growth family. In particular at least A₀X/2 distinct positive odd residuals survive for every sufficiently large n. Any prescribed positive t is eventually available. Choosing the first rank arbitrarily large makes A₀ as close to one as desired in the cubic-growth construction. It remains a separate problem to produce a prime among these residuals for every n.

## Reproducible integer check

`node infinite-rank-sieve.mjs` reproduces `infinite-rank-sieve-results.json`. The explicit first three (rank,prime-divisor) pairs are (7,13), (359,719), (46268329,92536657); their primality and divisibility b|F_(2ℓ) are independently tested, using exact trial division and fast doubling. Choose subsequent prime ranks greater than 2^100000 and then increasing at least cubically. For every one of the 24 sample parameter sets, each positive tested residual has square below 2^100000. The rank-height bound therefore rules out *every* later selected prime in these finite samples. They cover both parities and three choices of t through targets around 2^7680.
