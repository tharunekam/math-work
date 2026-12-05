# Private largest prime factors for every small Fibonacci shift at almost every input

Let X grow, L=log(2X), and fix η>0. Put
```
log Y = L log log L / ((3+η) log L).
```
For all but o(X) integers n in [X,2X], every distinct eligible shift x=F_s+F_t²≤Y has a largest prime factor P⁺(n−x)>Y occurring with exponent exactly one. That prime divides no other n−z among all distinct shifts z≤Y. Consequently these residuals generate a direct summand of the positive rationals of rank equal to their number, simultaneously for the full grid and every subcollection. For either parity there are ≍(log Y)² such distinct eligible shifts. The exceptional set even has size O_η(X/(log X)^(η/2)) for sufficiently large X.

More generally use any deterministic set D⊆[0,Y] of at most O(L^a) distinct shifts, replace 3+η by a+1+η, and keep Y of that form. The set D may depend on X and the conclusions hold at once for all applicable parity restrictions. This version allows the largest private factor to exceed the diameter by many orders of magnitude, e.g. take shifts only up to exp(b√L), with a=1.

## Smooth and square-divisible residuals

Write Ψ(2X,Y) for the number of Y-smooth positive integers up to 2X. With u=L/log Y and σ=1−log u/log Y, Rankin's elementary Euler-product inequality gives
```
Ψ(2X,Y)/(2X) ≤ exp(−u log u) ∏_{p≤Y}(1−p^(−σ))^(−1).
```
Here σ≥3/4 eventually, so all higher prime-power terms in the logarithm of the product are O(1). For the first terms put t=log p/log Y. Convexity on [0,1] gives u^t−1≤(u−1)t. Mertens' bound ∑_{p≤Y}1/p≤log log Y+O(1), and the Chebyshev estimate ∑_{p≤Y}(log p)/p=O(log Y), show that the logarithm of the product is at most log log Y+O(u). Thus Ψ/(2X)≤exp(−u log u+log log Y+O(u)). The displayed choice of Y gives u log u=(a+1+η+o(1))log L, whereas log log Y≤log L and u=o(log L). A union bound over D bounds the smooth exceptions by O_η(X L^(−η/2)).

For the other exceptions, n−x divisible by p² for some prime p>Y occurs at most O(X/Y+√X) times per shift, by summing 2X/p²+1 for Y<p≤√(2X). Multiplication by |D| keeps this o(X L^(−η/2)). On the remaining inputs each largest prime exceeds the entire shift diameter and occurs to the first power. If it divided two residuals it would divide their nonzero difference of size ≤Y, which is impossible. The indicated valuation columns therefore form an identity matrix. This gives the integral direct-summand and rank conclusions.

There are O((log Y)²) ordered Fibonacci shifts by exponential growth. For the lower bound take K proportional to log Y, small enough that 2^(5K)≤Y, and the two separated parity-correct index intervals of LinearPrimeDivisorMatching.md. Their ≫K² shifts are all distinct. No primality of a residual is required in this argument.

Reference for the Euler-product inequality: J. D. Lichtman and C. Pomerance, Explicit estimates for the distribution of numbers free of large prime factors, formula (1.2), https://math.dartmouth.edu/~carlp/smoothfinal.pdf .
