# Which Ramsey recurrences allow an oscillating diagonal?

The classical Pascal upper bound and several constructive lower recurrences still allow a nonconvergent diagonal root sequence when imposed together on positive integer arrays. The example below obeys the exact boundary values, symmetry, monotonicity, all-index Pascal inequality, the sum lower bounds in Corollaries 1 and 3 of Xu, Shao and Radziszowski, and their Theorem 2 doubling inequality. Both subsequential limits exceed the familiar square-root-of-two lower envelope and lie below two. The array represents a numerical obstruction to deriving convergence from those conditions. It makes no assertion about the value of a Ramsey number.

Write a,b for shifted clique sizes. Thus T(a,b) corresponds to R(a+1,b+1). The constructive inequalities being tested are given in Theorems 1–2 and Corollaries 1 and 3 of X. Xu, Z. Shao and S. P. Radziszowski, *More Constructive Lower Bounds on Classical Ramsey Numbers*, SIAM Journal on Discrete Mathematics 25 (2011), 394–400. The authors also discuss the diagonal/off-diagonal increments and their relation to the root-limit question. [Article](https://doi.org/10.1137/10080868X) [Author-hosted PDF](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/xsr.pdf).

## Construction

Set ρ=7/4. Define A(0)=1, A(1)=2 and A(t+1)=⌊ρA(t)⌋ for t≥1. Put g(0)=g(1)=0 and g(2)=1. For each N=3·4^j, increase g by one on every step from N to 3N and keep it constant from 3N to 4N. More explicitly, g(n)=n−N/3 for N≤n≤3N and g(n)=8N/3 for 3N≤n≤4N. These definitions agree at the endpoints. Put h(n)=A(g(n)).

For positive a,b, define f(a)=(a−3)_+, U(a)=(a−1)(a−2)/2 and d(a)=(a−512)_+. All terms in

    B(a,b) = ab + (a−1)(b−1) + 1 + (b−1)f(a) + (a−1)f(b)
    W(a,b) = U(a)U(b)
    E(a,b) = d(a)² d(b)² h(min(d(a),d(b)))
    T(a,b) = B(a,b) + W(a,b) + E(a,b)

are nonnegative integers. In particular U(1)=U(2)=0. Each term is symmetric and nondecreasing in each positive argument. Direct substitution gives T(1,b)=b+1.

## Constructive sum lower bounds

The excess of B(a+c,b) over B(a,b)+B(c,b) is

    b−2 + (b−1)[f(a+c)−f(a)−f(c)] + f(b).

The square bracket is nonnegative and is at least one if a,c≥2. Also f(b)≥1 for b≥4. The identity U(a+c)−U(a)−U(c)=ac−1 proves superadditivity of W. The inequality d(a+c)≥d(a)+d(c) and monotonicity of h give the same property for E, since a squared sum of two nonnegative integers dominates the sum of their squares. Therefore for b≥2,

    T(a+c,b) ≥ T(a,b)+T(c,b) + bonus,

where bonus is b−1 whenever b≥4 or a,c≥2, and b−2 in the remaining cases. These are the stronger of the two published sum bonuses at those indices. Symmetry supplies the corresponding inequalities in the other coordinate.

## The mixed doubling lower bound

The construction also satisfies T(2a,b)≥4T(a,b−1)−3 for all a≥1 and b≥4. The shifted parameters are exactly those of R(2k−1,s)≥4R(k,s−1)−3. The tail E alone satisfies the inequality with zero correction, since d(2a)≥2d(a) and its second-coordinate factors are nondecreasing.

For the polynomial part, U(2a)−4U(a)=3(a−1) and U(b)−U(b−1)=b−2. For a=1, B(2,b)=4b−3 and the boundary gives equality for B+W. For a=2 the deficit of B is 5b−19 and the surplus of W is 3U(b), which dominates it for b≥4. For a≥3, b≥4 the deficit of B is 8ab−26a−15b+41. Twice the excess of W over this deficit, written with u=a−3 and v=b−4, is

    54 + 30u + 20v + 8u² + 6v² + 11uv + 3uv² + 4u²v.

All coefficients are positive.

## The global Pascal upper bound

For a,b≥2 define the Pascal slack of a function Q to be Q(a−1,b)+Q(a,b−1)−Q(a,b). The initial part ab+(a−1)(b−1)+1 has slack 2ab−3a−3b+4. The slack of (b−1)f(a) is (b−1)f(a−1)−f(a)≥−1, since f has increments at most one. The transposed term has the same bound. Consequently B has nonnegative slack everywhere. When a=2 the only possibly negative correction comes from the transposed term, and the slack at a=b=2 is exactly zero.

The term W has nonnegative slack for a,b≥5 because 2U(j−1)≥U(j) then. If a=2 it contributes no deficit. If a=3 its deficit is b−2, while the available B slack is at least 3b−7. If a=4 and b≥4 its deficit is at most 3(b−2), while the B slack is at least 5b−10. Symmetry covers the other cases. This proves the upper bound for B+W alone.

For E, there is nothing to absorb if d(a)d(b)=0. Otherwise assume d=d(a)≤e=d(b), so a,b≥513 and W has nonnegative slack. The B slack is now at least 2ab−3a−3b+2. For d=e, the possible deficit of E is

    d⁴h(d) − 2(d−1)²d²h(d−1).

For d≥16 this is nonpositive since 4h(d)≤7h(d−1) and 7d²≤8(d−1)². For d=1 through 15 its exact values are 1, 24, 99, 416, 1000, 3744, 8232, 21504, 43497, −452600, −697807, −1030176, 74191, 114856 and 62100. Even the largest is smaller than the B slack at a=b=513.

For d<e, the deficit of E is

    d²(2e−1)h(d) − (d−1)² e² h(d−1).

For d≥6 it is nonpositive: h(d)≤2h(d−1), 4d²≤6(d−1)² and e≥7. For 1≤d≤5, h(d)≤8 bounds the deficit by 400e. Since a≥513 and b=e+512, the B slack already exceeds 400e. Thus T(a,b)≤T(a−1,b)+T(a,b−1) globally. The exact boundary values now imply the standard binomial upper bound T(a,b)≤binom(a+b,a) by induction.

## Two distinct limiting roots

For t≥1 the multiplication rule gives (2/3)ρ^(t−1)+4/3 ≤ A(t) ≤ 2ρ^(t−1). The lower inequality follows by subtracting 4/3 in the recurrence A(t+1)≥ρA(t)−1. The upper follows from discarding the floor. Therefore log A(t)=t log ρ+O(1).

Along n=512+N with N=3·4^j, g(n−512)=2N/3. Along n=512+3N it is 8N/3. On either subsequence the polynomial factors in T(n,n) contribute O(log n) to its logarithm. The normalized logarithms converge to (2/3)log ρ and (8/9)log ρ respectively. Over the full sequence g(n)/n lies between 2/3 and 8/9 after the first two values, so these are the actual liminf and limsup. The corresponding root values are about 1.452196433 and 1.644499785.

The adjacent difference T(n+1,n)−T(n,n) already grows faster than every polynomial. Its E contribution is (2d+1)d²h(d) for d=n−512>0. The adjacent ratio T(n+1,n)/T(n,n) nevertheless tends to one since both terms have the same exponential weight h(d) and the polynomial prefactors have ratio tending to one. Even this strong absolute increment property leaves the surrogate diagonal roots oscillatory.

## Verification scope

The companion program performs exact integer tests through 1,024 with targeted additional tests at the shifted transition scales. It checks all 1,046,529 interior Pascal inequalities, all 1,048,576 binomial bounds, 522,752 doubling inequalities, and 3,502,176 small-domain sum inequalities plus 15,000 additional sum tests. The all-index argument above supplies the infinite statement. The Lean proofs of the pivot splice concern actual finite graphs. This array construction concerns which consequences follow from the specified numerical relations alone.

The synthetic fixed-index bands do not reproduce all known Ramsey estimates. For example T(2,b)=4b−3 for b≥3, whereas the genuine R(3,b+1) has order b²/log b. This identifies a specific additional family of graph-theoretic facts outside the obstruction. [J. H. Kim, Random Structures & Algorithms (1995)](https://doi.org/10.1002/rsa.3240070302).
