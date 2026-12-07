# Full polynomial lifts of the parabola through degree eight

For every prime p≥11 a polynomial f∈F_p[t] of degree at most eight gives a genuine full B₃ graph {(x,x²,f(x)):x∈F_p} if and only if its degree is exactly three. The proof for degrees at most six is in FullParabolaLiftDegreeSix.md. Here is the additional argument for seven and eight, with a uniform large-prime proof and finite arithmetic covering the remaining primes.

## The split-cubic parameter

Fix t,u∈F_p. Let T_u be the set of v such that Z³+uZ−v has all three roots in F_p, counted with multiplicity. For v∈T_u add t to each root; the resulting unordered triple has fixed first and second power sums, while its multiset distinguishes v. Write c_j for the coefficient of Z^j in f(t+Z). The third-coordinate sum of the three lifted sites, up to an additive constant independent of v, is

    A(t,u) v² + B(t,u) v,
    A=3c₆−8u c₈,        B=3c₃−5u c₅+7u² c₇.

Indeed the power sums P_j of the roots satisfy P_j=−uP_(j−2)+vP_(j−3), with P₀=3, P₁=0, P₂=−2u. In particular P₆=−2u³+3v² and P₈=2u⁴−8uv². If A≠0 and −B/A is a sum of two *distinct* members of T_u, the full graph fails B₃. If A=B=0, two distinct values of v also suffice.

## Every target is a sum of two distinct splitting values for p≥900

Fix u≠0. For target d=0, the set T_u is symmetric. It contains a nonzero v by the nonzero-level binary conic count in FullParabolaLiftDegreeSix.md, with ab(a+b)≠0. Use v and −v.

For d≠0 take the two splitting fields over F_p(v) of Z³+uZ−v and Z³+uZ−(d−v). Geometrically each has group S₃: the cubic map has degree three, two simple finite critical points with distinct nonzero opposite critical values ±h, and ramification index three at infinity. The group contains a transposition and is transitive. The second finite branch set is {d±h}. Translation by nonzero d cannot stabilize a two-point set in characteristic p>3. Each cover consequently has a finite branch point unramified in the other. The geometric intersection of the two normal extensions is trivial: the kernel of its quotient from the first S₃ contains inertia at that branch point, a transposition, and a transposition normally generates S₃. Thus the geometric group of the compositum is S₃×S₃. The arithmetic group embeds in the same product; the degree-36 cover has no constant-field extension and its smooth projective model is geometrically connected.

There are at most four finite branch points. Their inertia in the compositum has order two, since tame inertia is cyclic and its projections have exponent at most two. Infinity has order three by the same argument. Riemann–Hurwitz now gives

    2g−2 ≤ 36(−2+4/2+2/3)=24,  so g≤13.

At most 4·18+12 geometric points lie above the branch points and at most 36 lie above v=d/2. By Hasse–Weil the total number of rational points is at least p+1−26 sqrt(p), greater than 120 for p≥900. A rational point off those excluded fibres supplies two distinct values v and d−v: both cubics split in the residue field F_p, because all their integral roots belong to the simultaneous splitting field. This proves the target-sum assertion uniformly in u and d. Standard curve facts used here are the tame Riemann–Hurwitz formula and the Hasse–Weil bound; see Abigail Ebin, Deborah Hur, Aaron Katz and Vladislav Shchogolev, *A New Construction of Maximal Curves*, Theorems 1.6 and 2.2, https://www.math.colostate.edu/~pries/Preprints/00DecPreprints/05VIGRE.pdf .

At degree d=7 or 8 fix any u≠0. The polynomial A(t,u) in t has degree d−6 with nonzero leading coefficient 3 binom(d,6) times the leading coefficient of f. Choose t with A≠0. The target-sum assertion immediately supplies a collision.

## Finite verification up through p=887

If at one fixed u the restricted sumset T_u plus T_u (distinct values only) has h omitted field elements, validity of the graph would imply

    p ≤ (d−6)+(d−3)h.

The at most d−6 roots of A account for the first term. For every omitted value e the equation B(t,u)+eA(t,u)=0 has at most d−3 solutions: its leading term is 3 binom(d,3) times the leading coefficient of f, independent of e. This bound is exact enough to exclude both degrees when 2+5h<p. Testing a square u=1 and a nonsquare suffices for the search below; scaling all roots explains why these represent the two nonzero classes. The exact finite table finds a qualifying u for every prime 97≤p<900. There are 150 tested primes from 11 to 887 altogether.

At primes from 11 through 89 use a separate direct test of the Taylor conditions at every t,u. Multiplying the output by a nonzero constant normalizes the leading coefficient to one, and shifting the input makes the degree-six coefficient one for degree seven, or the degree-seven coefficient zero for degree eight. Such an input shift merely performs an invertible affine change on the first two coordinates. Terms of degrees at most two in f are irrelevant. Enumerate coefficients in the remaining degrees with these normalizations. At t=0 the constraints ignore the degree-four coefficient, so first scan the choices in degrees three, five and (when free) six. Reject every assignment admitting one of the explicit quadratic collisions above; then try all degree-four values only on the survivors. Test the remaining centres t using the binomial translation formula. Across the forty prime-degree cases, 3,839,574 first-stage coefficient choices reduce to 138; all 1,696 subsequent degree-four completions have a genuine prohibited pair. No probabilistic assumption enters this small verification. The intermediate integers in both arithmetic checkers lie below 2^53. The p=11,13 result also agrees with the separate all-function enumeration. For p=5,7 an all-function statement was separately established there, with polynomials interpreted as functions modulo t^p−t.

This classification adds full degree-seven and degree-eight lifts to the previously controlled physical field models, conditional on the same integer gap test. It does not assert that an arbitrary integer B₃ row admits such a model. The arithmetic checks are reproducible JavaScript rather than a Lean certification of the curve argument.
