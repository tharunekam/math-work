# Exact frequency of a shared prime in an arithmetic progression

For a normalized finite offset set D of at least two elements let C(D) be the common deficits h≥0 for which every h+d is an eligible Fibonacci shift. Fix a positive modulus m and a residue a for the base n. In each progression one of three outcomes holds. The first has positive lower relative density and X^(1−o(1)) examples with growing common largest-prime multiplicity. In the second the counting function is asymptotic to κX/(φ(m)log X) for an explicit positive integer κ. In the third it is ν log X+O(1) for a computable ν≥0, including a bounded set when ν=0. Here X counts bases up to X over all integers. The classification concerns prime summands shared simultaneously by the whole pattern.

## Exact description of the common deficits

Use E={0}∪{F_j:j≥2} and Q={F_j²:j≥2}. The [joint finite reduction](CLASSIFICATION-OF-COMMON-PRIME-PATTERNS.md) describes C(D) as the following exact union.

* Include the finite eligible translates from the rectangle with B=max D, K≥6, B<F_(K−3), indices s≤2K and t≤K.
* For every c with c+D⊂E include c+F_t² for t≥4 such that F_t is odd or all positive elements of c+D are odd. If 0 occurs, F_t² itself is eligible because its alternative pair is (2t−2,t−2); these indices are never both divisible by three.
* For every c with c+D⊂Q include c+F_s for s≥2 such that F_s is odd or all elements of c+D are odd.

All inclusions follow by explicit witnesses. For necessity choose one eligible representation at each different offset. If the maximal squared index exceeds K, the near-collision lemma forces every shift except the center to use that exact squared index. Its positive Fibonacci offsets must be odd when F_t is even. If all ordinary indices agree, an even ordinary Fibonacci value requires every square to be odd. In every other case all selected indices fit the rectangle. Thus the eligibility restrictions displayed here are necessary for the corresponding cases. Both sets of possible c are effective finite lists.

## The three outcomes

A ray in this union consists of c+f(j), with f(j)=F_j or F_j² and the stated index and parity restrictions. Call a ray supported if at one allowed j the number a−c−f(j) is a unit modulo m. This is decidable by one Fibonacci state period modulo lcm(2,m). A supported ray has a whole periodic index class of such seeds. The positive-density proof on that ray applies within the fixed progression using the reduced prime class. For the growing largest-prime conclusion use fixed slope lcm(2,m), the compatible parity lift and that same thinned index class in the admissible tuples of the preceding note. Nonnegative fixed translations change neither distribution estimates nor the following prime-free interval, which grows beyond max D. This gives the first outcome.

If every ray is unsupported, let R be the set of distinct h in the finite rectangle with gcd(a−h,m)=1. Every prime at a ray deficit divides m. A reduced finite deficit h supplies (1+o(1))X/(φ(m)log X) bases by the prime number theorem in its fixed reduced class. Double intersections for distinct finite h are O_D(X/(log X)²). With κ=|R|>0 the remaining rays collectively contribute O_D,m(log X) bases. This proves the second outcome.

If κ=0 as well, every common odd prime is one of the finitely many odd divisors p of m. For each ray type f and each intercept b=p+c, collect the union J_(f,b) of all index residues modulo a common state period T for which that ray is eligible and b+f(j)≡a mod m. Finite initial indices and the finite rectangle contribute O(1). Distinct intercepts in one type give only finitely many coincident values because consecutive Fibonacci values and consecutive Fibonacci squares have gaps tending to infinity. Between the two types there are also only finitely many coincidences: the two Fibonacci numbers bracketing F_t² are F_(2t−2)=F_t²−F_(t−2)² and F_(2t−1)=F_t²+F_(t−1)². Their distances both tend to infinity. Consequently the exact logarithmic coefficient is
```math
 \nu=\frac{1}{T\log \varphi}\left(
 \sum_b |J_{F,b}|+\tfrac12\sum_b |J_{F^2,b}|\right),
 \qquad \varphi=(1+\sqrt5)/2 .
```
Binet’s formula counts indices in each fixed class with bounded endpoint error. This proves the third outcome, including finiteness when all these sets are empty.

## A progression where only the odd prime 31 can work

Take D={0,1,2,3,5,8,13}, m=83,886=2·3·11·31·41, a=47,386. The finite classifier gives C(D)={4}∪{F_t²:t≥4, 3∤t}; the isolated even shift 4 comes from the finite rectangle. The even base class excludes every odd prime at h=4. On the whole progression a common odd prime exists **exactly** at
```math
 n=31+F_{20j}^2, \qquad j\ge1,\quad 3\nmid j.
```
At every such base the only common prime is 31. It represents not only these seven targets but n and n+F_s for every s≥2. The leading coefficient is 1/(60 log φ). The first base is 45,765,256.

To prove the claim, Fibonacci states return to (0,1) after 120 steps modulo 83,886. For all 120 residues t, the least residue e≡47,386−F_t² is divisible by at least one of the five prime factors of 83,886. If p≡e is itself prime, that divisor divides p, so p is among the five. Testing the five exact primes against all 120 index classes yields only p=31, and only t≡20,40,80,100 mod 120. These are exactly the indicated indices. The converse is immediate by the state period and the admissible-square representation. The exact exhaustive table is in [the replay](rigid-prime-31.mjs).

The smaller pattern of five consecutive inputs illustrates the other alternatives: in unrestricted bases its possible deficits {2,3} give 2X/log X asymptotically. In the progression n≡0 mod 6 the only base sharing an odd prime for the five inputs is n=6, with prime 3. Four consecutive targets have positive lower density of common-prime bases in the unrestricted class. These statements leave the full single-input conjecture open.
