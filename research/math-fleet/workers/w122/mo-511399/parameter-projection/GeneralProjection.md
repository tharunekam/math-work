# An exhaustive projection in the family parameter

Write `z = k²`. In each of the two published four-input families the square condition is `(x+1) F(x,z) G(x,z) = w²`, where `F = 1+b(k)x` and `G = 1+c(k)x`. Put `F = d u²` with squarefree `d`. Every prime of `d` divides either `x+1` or `G`, since its valuation in `F` is odd. The explicit integer Bézout identities in Resultants.lean show that any common divisor of `F` and `G` divides the following polynomial independently of `k`.

| Family | Polynomial divisible by each common divisor |
| --- | --- |
| Sadowski | `(x²+x+1)(x²+3x+1)` |
| Andrašek | `x³+7x²+11x+1` |

Hence **every positive marked input** comes from one of finitely many squarefree values of `d` for its fixed `x`. The implementation factors the displayed polynomials and `x+1`. It retains primes at which `F` can vanish for some `k`, and classes for which `d u² = 1 (mod x)` is locally possible. Resultants.lean also proves the integer projection equations. Put `D = dx` in both families. For Sadowski use `Y=du`, `Z=k`, `N=d(2x+1)`. For Andrašek use `Y=2du`, `Z=2k²-3`, `N=d(4-5x)`. In both cases `Y²-DZ²=N`.

For an arbitrary positive solution of this equation let `g=gcd(Y,Z)`, `m=N/g²`, and `M=|m|`. The reduced coordinates `y=Y/g` and `q=Z/g` are coprime, and `gcd(q,M)=1`. Thus `y≡sq (mod M)` for some square root `s` of `D` modulo `M`, and `p=(y-sq)/M` is coprime to `q`. When `D` is nonsquare, direct rationalization gives

`| (sqrt(D)-s)/M - p/q | = 1 / (q² (sqrt(D)+y/q))`.

For `D≥4` this is strictly less than `1/(2q²)`, so Legendre's theorem places `p/q` among the regular continued fraction convergents. For `D=2,3`, the inequality also follows if `N≥0` or `Z²>|N|`, when `y/q ≥ 1`. Direct enumeration covers the remaining small denominators. The denominator bound terminates the convergent search. If `D` is a square then `(Y-sqrt(D)Z)(Y+sqrt(D)Z)=N`; signed divisor pairs recover every positive solution. The final integer-square test checks the full cubic and retains its ordinate.

The initial run covers both families for **every** `1≤x≤512` and `3≤k≤10^150`. Sadowski gives 25 known pairs and Andrašek gives 45, with no additional pair. The enumerated square classes total 3,121 and 5,036 respectively. For independent controls we compared both signs of the generalized Pell solver with direct enumeration on 4,920 equations, compared all 200 class decompositions through `10^30` on the first 100 inputs with SymPy's separate LMM implementation, and recovered every directly computed full mark for `x≤512, k≤150`. On the middle-factor-square subset the two independent implementations also give identical complete summaries through `x≤8192, k≤10^150`. The family definitions, published marks and prior bounds are in the adjacent polynomial-four packet.

Run `python all_classes.py 1 512 150` to reproduce the first full projection. Each output line represents a completed input and family. `Resultants.lean` compiles under Lean 4.33.1 with `import Init`.
