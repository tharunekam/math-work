# Additional positive inputs in the integral-doubling family

For a positive integer v, consider the slopes (1,4v+4,(4v+3)²). The two guaranteed inputs are v and 4v+1. The complete positive integral doubling theorem shows that every pair of marked inputs related by doubling occurs on one of these curves. [Doubling theorem](https://github.com/tharunekam/math-work/blob/4421bf12c860661686988e986e0be5734193a017/research/math-fleet/workers/w122/mo-511399/integral-doubling/RESULTS.md)

## Fixed-input results

The direct modular scan tested all 81,919,934,464 pairs in 1≤v≤1,249,999, 1≤x≤65,536. It retained all 81,919 guaranteed marks inside the box. An independent square-class sieve covered 1≤v≤10¹², 1≤x≤2,048. The continued-fraction census covered 1≤v≤10²⁰⁰⁰, 1≤x≤2,048, and 1≤v≤10¹⁵⁰, 1≤x≤262,144. The wider continued-fraction run examined 573,025,407 convergents over 2,272,118 square classes and recovered all 327,679 in-range guaranteed inputs. The two additional marks were

| v | Slopes | Additional (x,y) | Guaranteed inputs |
| --- | --- | --- | --- |
| 8 | (1,36,1225) | (4,1885) | 8,33 |
| 36 | (1,148,21609) | (13,87010) | 36,145 |

If 1≤v≤10¹⁵⁰ and v differs from 8 and 36, any six-input solution on this family needs four additional inputs above 262,144. Both rows in the table are earlier Vieta-search examples. On these two curves, full three-factor Pell projection through x≤10²⁰⁰⁰ found exactly the three listed inputs. The projection covered 72 and 120 streams, respectively, and verified 7,058 and 7,890 norm records. The integral-input problem for general triples remains open. [Earlier Vieta search](https://github.com/tharunekam/math-work/tree/fd9a9e93f0b05634709fd3c1f9bbc01560ecb710/research/math-fleet/workers/w122/runs/mo511399/elliptic-vieta-independent)

## Reducing the parameter to continued fractions

Fix x≥1. Put r=4v+3, b=r+1, L=1+bx, Q=1+xr² and f=x²+3x+1. We want (x+1)LQ square. The identity xQ−f=L(xb−2x−1) implies gcd(L,Q) divides f. Every prime occurring to odd multiplicity in L therefore divides (x+1)f. Write L=d t² with squarefree d, so d is an odd squarefree divisor of (x+1)f, coprime to 4x. Since L≡1 mod 4x, d is a square modulo every odd prime of x, and d≡1 mod 4 if x is odd or mod 8 if x is even. These implications justify the first filters.

Let e be the squarefree part of (x+1)d. The desired square condition forces Q=e w². For odd primes p dividing e it follows that −x is a quadratic residue modulo p, since x and r are both nonzero modulo p and x r²≡−1 mod p. The congruence e w²≡x+1 mod 8 supplies another necessary filter. cf_classes.py enumerates every surviving pair (d,e).

The equation e w²−x r²=1 shows that r/w is reduced. If xe=h² were a square, the positive integers h w−xr and h w+xr would have product x. The second factor already exceeds x. Hence xe≥2 is nonsquare. The error in the rational approximation to √(e/x) is

    √(e/x)−r/w = 1/[w²(√(xe)+xr/w)].

We have xr≥w because e((xr)²−w²)=xr²(xe−1)−1≥0. The denominator in parentheses is strictly greater than two. Legendre's theorem therefore makes r/w a regular continued-fraction convergent of √(e/x). This gives a complete enumeration up to any specified positive v bound. [F. Beukers, Elementary Number Theory, Theorem 8.1.5](https://www.staff.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf#page=88)

For D=xe use the complete quotient (√D+P)/H, initially P=0 and H=x. The next digit is A=⌊(⌊√D⌋+P)/H⌋, with P′=AH−P and H′=(D−P′²)/H. Use successive convergent pairs (p,q) and (pp,qq) initialized to (1,0) and (0,1), and a sign s initialized to 1. The three invariants are

    e q²−x p²=−sH,
    e q qq−x p pp=sP,
    H(e qq²−x pp²)=s(D−P²).

The next convergent is (Ap+pp,Aq+qq) and its norm e(Aq+qq)²−x(Ap+pp)² equals sH′. Thus every norm-one solution is found by checking s=1, H′=1. The code recomputes the norm in arbitrary-precision integers before testing r≡3 mod 4 and L/d square. It stops when the nondecreasing convergent numerators exceed 4V+3. Convergents.lean checks the invariant update, primitivity, the square-radical exclusion and the approximation inequality. [Kernel output](lean-check.txt)

## Independent checks

scan.cpp uses all square residues in 19 moduli as a bit sieve on v, then an exactly corrected integer square root on the surviving positive integers. Its declared coefficient, x and v limits keep every product below 2¹²⁸. classes.py separately enumerates every residue t modulo 4x with d t²≡1 mod 4x. sparse.cpp follows the corresponding quadratic progression of v and directly tests d(x+1)Q with GMP. These two methods agree with the continued-fraction result on their overlapping ranges. receipt.py also multiplies and square-tests every pair for 1≤v≤500, 1≤x≤2,048.

When the single middle factor 1+(4v+4)x must also be square, there is no upper bound on x in the result for 1≤v≤1,249,999. At the universal input x=v the other two factors already give a square, because 1+v(4v+3)²=(v+1)(4v+1)². A second input with square middle factor would appear as the second solution in the exhaustive two-factor census for q=4v+3. The census contains 145 two-input pairs among 4,999,999 q values, with a maximum of two. Exactly 47 of those rows have the required q. On all 47 the alternative input has nonsquare middle factor. square_middle.py checked the full table and its published SHA-256. The unbounded-x conclusion is conditional only on the arithmetic completeness of that earlier census. [Source census and receipt](https://github.com/tharunekam/math-work/tree/4421bf12c860661686988e986e0be5734193a017/research/math-fleet/workers/w122/mo-511399/square-ratio)

## Reproduction

Run reproduce.sh with the local directory of the pinned square-ratio checkpoint as its only argument. The C++ programs require a compiler supporting unsigned 128-bit arithmetic and GMP. Python requires SymPy. The auxiliary Lean proofs use Lean 4.33.1. [Detailed interval counts](receipt.json) · [Full projection output](projections.jsonl) · [Square-middle check](square-middle.json)
