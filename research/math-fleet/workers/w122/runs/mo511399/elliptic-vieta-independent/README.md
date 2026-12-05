# Elliptic-curve searches for MO 511399

The registered existence question remains open. The largest set found in the new coefficient search has three positive inputs. For (1,36,1225), the inputs 4, 8 and 33 give square roots 1885, 5049 and 40426. For (1,148,21609), the inputs are 13, 36 and 145. The established five-input result belongs to earlier authors. [MathOverflow question](https://mathoverflow.net/questions/511399) · [Dujella's problem list, Problem 1.5](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf)

## Descent for a restricted class of coefficients

Write F(x)=(1+ax)(1+bx)(1+cx), S=a+b+c, B=ab+bc+ca and C=abc. Put Δ=S²−4B. An earlier W10 observation gives C∣Δ if three signed integral points with distinct integral abscissae lie on one rational affine line. Comparing the coefficients of F(x)−(mx+q)² with a product of three integral linear factors shows m²≡B, 2mq≡S and q²≡1 modulo C. The same coefficient comparisons make rational m and q integers. The congruences give the claimed divisibility. The tangent at (0,1) has third abscissa Δ/(4C). [Earlier chord observation](https://github.com/tharunekam/math-work/blob/3e74c3dc6c37e3f680c6f6a6e55a0a80f7c34128/research/math-fleet/workers/w10/runs/20261205T0208Z-six-input/shape/chord-divisors.md)

Suppose a,b,c are positive, gcd(a,b,c)=1 and Δ=kC for an integer k. Any six-input example with a common coefficient divisor gives a primitive example on multiplying the inputs by that divisor. In this restricted class, permute the coefficients into increasing order and put

    c′=kab+2a+2b−c.

Both c and c′ solve the same quadratic. Its constant term gives cc′=(a−b)². The replacement preserves the common divisors of a,b,c. If a<b≤c then 0<c′<b, so the sum strictly decreases. If a=b, the original equation gives c=a(ka+4), whence primitivity forces a=1. Thus all candidates arise by reversing these mutations from (1,1,k+4) with k≥−3. The case k=0 consists of the squared additive triples (m²,n²,(m+n)²), with coprime positive m,n.

For all k the following integer recurrence produces the same tree. Set A₀=0, A₁=1 and Aᵢ₊₁=(k+2)Aᵢ−Aᵢ₋₁+2. The three coordinates are A_m,A_n,A_(m+n), where m,n are coprime and positive. For k≠0 the expression 1+kA_j/2 equals T_j(1+k/2), with T_j the Chebyshev polynomial. Its addition formula gives A_(m+n)+A_(m−n)=kA_m A_n+2A_m+2A_n. Starting at indices (1,1,2), inverse mutations produce exactly the coprime sum triples by the subtractive Euclidean algorithm. Zero or duplicate slope values are discarded. The k=0 recurrence gives the stated squares directly. When k>0 and 4∣k, x=k/4 is a positive mark by 4F(x)=(2+Sx)². The left side is divisible by four, so 2+Sx is even.

Vieta.lean compiles eight elementary declarations in Lean 4.33.1. They cover the divisibility argument from coefficient equalities, preservation and descent under the mutation, the terminal equation, the tangent identity and the three exhibited squares. The recurrence classification above is a mathematical argument. The compiled source imports only Init. [Lean output](vieta-lean.stdout)

## Coefficient and section searches

The finite scan used −3≤k≤256, 1≤m<n, gcd(m,n)=1 and m+n≤24. For each of the 22,879 retained parameter triples a<b<c it checked every 1≤x≤65536 by a modular sieve and an exact GMP square test for every survivor. Exactly 9,220,685 candidates survived, yielding 5,972 marked occurrences. Two triples had three marks. A direct Python scan independently checked all 223 models in a smaller box. [Census](chord-tree-256.tsv)

For the first infinite arm (a,b,c)=(1,k+4,(k+3)²), k≥1, take P=(0,1) and T in the four rational points of order dividing two. Among nP+T with 1≤|n|≤8 the positive integral abscissae consist of k+1 for all k, k/4 for 4∣k, and 3 when k=1. The x-coordinates for −n are already covered because T=−T. Other rational points, other arms and higher multiples remain possible.

The code computes each rational coordinate in Q(k). If its reduced quotient and remainder give f=Q₀+R/Q, let d>0 clear the coefficients of Q₀. An integral value forces dR/Q to be integral. Beyond the last nonnegative real root of Q, dR, Q−dR and Q+dR the inequality 0<|dR|<|Q| excludes an integral value, since deg R<deg Q. The calculation uses exact rational root isolation and evaluates every remaining integer parameter. Polynomial coordinates are reported separately. Every nonsingular specialization remains an elliptic curve since 1<k+4<(k+3)² for k≥1. Specializations of the coordinate functions use their reduced fractions. An infinite coordinate contributes no mark. [Exact section results](vieta-sections-result.json)

## Published S-integral point tables

Rafael von Känel and Benjamin Matschke tabulate S-integral points at conductors ≤1000 using the first 20 primes and at conductors ≤100 using the first 10,000 primes. The source files contain 45,456 and 1,724 affine points, counting both ordinate signs. The script checks every input against its Weierstrass equation. Only curves with three rational finite branch roots contribute. Rational 2-torsion on these integral minimal models has x denominator dividing four, so every finite rational branch point is in the source tables. Exactly 429 distinct fully split models contribute 3,169 distinct source abscissae, counted separately on each model. Adding one round of every signed pairwise secant sum and tangent double gives 5,852 abscissae. [Original tables, formats and attribution](https://bmatschke.github.io/solving-classical-diophantine-equations/#sIntegralPoints)

Each branch point is taken as the pole of the affine chart in turn. The companion possibilities are the identity and z=1/(x−e) for a finite branch root e. Both orientations are included. In oriented coordinates let the three finite roots be E₀<E₁<E₂. For a positive-slope normalization with scale h>0 and arbitrary rational origin u, the coefficients are h/(u−Eᵢ) and a positive marked abscissa is (z−u)/h. Thus E₂<u<z and (z−Eᵢ)/(u−Eᵢ) is a positive integer. With a common coordinate denominator cleared, two marked positions z,w must satisfy gcd(z−Eᵢ,w−Eᵢ)>E₂−Eᵢ for both i=0,1. Every valid marked set therefore gives a clique. These 3,432 oriented charts produced no four-clique, and hence no six-clique. This bound covers arbitrary rational origins for subsets of these point pools. A separate marked-origin census produced a maximum of two. As a positive control, the unrestricted-origin test recovered all five inputs on Petričević's (1,55,276) from five listed abscissae with origin zero withheld. [Arbitrary-origin census](arbitrary-origin-results.json) · [Marked-origin census](sintegral-result.json)

## Reproduction

Run these commands in this directory with Python, SymPy, GNU C++17, GMP, curl and Lean 4.33.1. The downloader checks both original tables by SHA-256. Lean ran at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

```sh
python3 get_data.py
python3 sintegral.py
python3 arbitrary_origins.py
g++ -O3 -std=c++17 chord_tree.cpp -lgmpxx -lgmp -o chord-tree
./chord-tree 256 24 65536
python3 control.py
python3 vieta_sections.py
lean Vieta.lean
```
