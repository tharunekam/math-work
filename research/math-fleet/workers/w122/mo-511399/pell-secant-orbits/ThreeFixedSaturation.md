# Independence and 2-saturation on every positive Pell parameter

Let n>0 and let (6n+1)(9n+4) be a square. Write a=n, b=3n+1, c=24n²+12n+1. Let E be the smooth monic curve with roots −ab,−ac,−bc. An input x gives the coordinate X=abcx and ordinate abc times a square root of the original product. Write P_h for the point with input h and positive ordinate. The points P_0,P_2,P_3 are independent. Their subgroup H together with full rational 2-torsion has no missing halves in E(Q): if 2Q belongs to H then Q belongs to H. The assertion holds for every positive parameter, independently of its full Mordell–Weil rank.

## The mod-2 calculation

The ordinary full 2-descent map records the square classes of X+ab,X+ac,X+bc. At any torsion root the zero entry is replaced by the product of the two other root differences. It is a homomorphism with kernel 2E(Q). The two signs of the ordinate give the same image. In the positive real component use the following four generators; T_ab is the point at X=−ab.

| Point | First class | Second class | Third class |
|---|---|---|---|
| P_0 | nb | nc | bc |
| P_2+P_0 | 3 | 3(2n+1) | 2n+1 |
| P_3+P_0 | b | 1 | b |
| T_ab | 3(8n+3)(8n+1) | 3(8n+3) | 8n+1 |

For the third row use 6n+1=S², 9n+4=T² as established in ThreeFixedInputs.md, and 1+3c=4bS². For torsion use c−n=b(8n+1), c−b=3n(8n+3). The remaining independent 2-torsion generator, at −ac, belongs to the other real component. A sum using it and any subset of the displayed generators cannot be a double.

We show a dependence among the four rows requires one of b, c, 3(8n+3) to be square. A dependence using P_0 forces c square by the second coordinate: c is coprime to n, 3, 2n+1 and 8n+3. Indeed c≡1 mod n,3,2n+1, and 8c≡−1 modulo 8n+3. With P_0 absent, using both the second and fourth rows forces (2n+1)(8n+3) square. The factors are relatively prime since their difference after multiplying the first by 4 is 1. The second factor is 3 modulo 8. Using the fourth but not the second forces 3(8n+3) square. Using the second but not the fourth makes the first coordinate 3 or 3b, each of odd 3-adic valuation. The third row on its own requires b square.

## A finite bound for the three auxiliary conditions

Use the single two-sided orbit Z+W√24=(11+2√24)(5+√24)^j, j an integer, Z=36n+11. This includes the two parameter orbits of ThreeFixedInputs.md after allowing W either sign, since (7+√24)(5−√24)=11−2√24. The third norm-25 orbit never has the required residue. Put ε=5+√24. Both 11±2√24 are greater than 1, hence ε^|j|<2Z.

In the cases b and 3(8n+3) there is an integer w such that w²=(6n+1)(9n+4)(kn+h), with (k,h)=(3,1) or (24,9). Put l=54k, U=ln, V=lw. This gives V²=U³+QU²+RU+D, where Q=54h+33k, R=(33h+4k)l, D=4hl². If c is a square, 3c=2S⁴+2S²−1, and U=6S², V=18S√c give V²=U³+6U²−18U. In every case X=9U+3Q, Y=27V give Y²=X³+AX+B, with the following exact coefficients and positive polynomial discriminants.

| Condition | A | B | Discriminant |
|---|---:|---:|---:|
| b square | −41553 | −1102248 | 254186582832900 |
| c square | −2430 | 37908 | 18596183472 |
| 3(8n+3) square | −2843100 | −1377810000 | 40669853253264000000 |

Here |A|<3·10⁶ and 0<Δ<10²⁰. Theorem 1 of Hajdu and Herendi gives log max(|X|,|Y|) ≤ 5·10⁶⁴ c1 log(c1)(c1+log c2), with c1=(32/3)√Δ(8+½log Δ)^4, c2=10⁴ max(16A²,256Δ^(2/3)). The displayed bounds give c1<10¹⁸ and c2<10²⁰. In every model X>2Z for n>0. Since ε>e this yields |j|<10¹⁰⁵. [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2)

## Congruences forcing j=0

The trace Z_j has Z_0=11, Z_1=103 and Z_(j+2)=10 Z_(j+1)−Z_j. This invertible integer recurrence covers both signs of j. At every prime p≥5 the three square conditions respectively require 12(Z+1), 54(Z²−4Z−23), and 3(2Z+5) to be squares modulo p, including zero. Each expression is a nonzero rational square multiple of the corresponding condition. The independent verifier computes the full pair period and begins with j mod 720720 satisfying Z≡11 mod36. The recorded primes leave only j≡0. For each new prime factor q, it evaluates j=0,M,2M,…,(q−1)M and confirms exact return of the ordered trace pair after q jumps. Only j=0 survives the recorded tests. Each of the three tests has 62 successful lifts, reaching the same 137-digit modulus. Direct final comparison gives M>10¹⁰⁵. The unique remaining integer j is 0, which corresponds to n=0, outside the theorem.

    node three-fixed-saturation.mjs

The verifier uses a second implementation of the arithmetic. The certificate generator worked in the quadratic ring, whereas the verifier uses the trace recurrence, modular companion matrices, a direct trial primality test, and a quadratic-residue table built from every square modulo each prime. The three verifications take 484, 493 and 479 modulus tests, including the initial tests. The exact coefficients and discriminants are reconstructed from the model transformations.

Consequently H has three independent free generators and its two independent 2-torsion generators. Indeed, reduction modulo two forces all free coefficients of a putative dependence to be even and the torsion sum to vanish. Halving the free coefficients gives an element of E[2] and iteration excludes every nonzero integral relation. Finally, if 2Q∈H its expression has even free coefficients and zero torsion term, so 2Q=2P for P∈H. Then Q−P∈E[2]⊆H. This proves the same saturation for every power of 2.
