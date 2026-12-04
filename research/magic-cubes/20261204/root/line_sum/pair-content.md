# Local restrictions on the three original-row column twists

Write the row as coprime positive integers (a,b,c) after a common projective
scaling. Its column groups use the rational cube classes of A=a³+b³,
B=b³+c³, C=c³+a³. These are original semi-magic coordinates.

A common divisor of A,B,C divides A+C−B=2a³ and cyclically 2b³,2c³.
In general gcd(A,B,C) divides 2 gcd(a,b,c)³, and in a primitive row it
divides 2. The general divisibility statement and its primitive and
prime-five corollaries are kernel-checked in ../CubeRowContent.lean.

Consequently no odd prime can divide all three positive cube-free class
representatives. In more detail: if an odd prime p divides the cube-free
parts of A and B, then it divides A and B. Primitivity forces each of
a,b,c to be a p-adic unit. We have a³ ≡ c³ ≡ −b³ mod p, so C ≡ 2a³
mod p. For p other than 3, this puts C/2 in the cubes of the p-adic unit
group by simple-root Hensel lifting. For p=3, the unit cubes modulo 9
are 1 and −1. A and B divisible by 3 therefore also vanish modulo 9,
so C ≡ 2a³ mod 9. A 3-adic unit is a cube precisely when it is ±1 mod 9
(e.g. use Hensel on (1+3t)³=1+9(t+3t²+3t³)). Thus at every shared odd
prime dividing two prescribed classes the third class is twice a local
unit cube. In particular three copies of the Elkies–Rogers rank-eleven
curve are impossible in an original row since 5 divides its cube-free
representative. More generally an identical class in all three positions
can only be 1 or 2: if class 4 then all three primitive sums are divisible
by 4, again impossible. In classes 1 and 2 no positive distinct sum
pair exists (respectively FLT exponent 3 and the rank-zero class 2);
hence no positive distinct original row has all three classes equal.
The last two classical curve facts are not part of the Lean receipt.

Independent finite product/quotient arithmetic in rank33.cpp checks the
89,094,721 ordered-by-type candidates (44,552,080 products and 44,542,641
quotients) using the 9,439 positive sum ratios on E_D, allowing the third
pair entirely unbounded. No common E_D class survives. The elementary
divisibility theorem supersedes this finite rank-33 calculation.

twist_screen.py checks 969 unordered triples (repetition allowed) from
seventeen recorded positive twists, using the shared odd-prime condition
and primitive homogeneous congruences modulo 64,81,49,13,19,31,37,61,73.
In each modulus it allows ALL cube residues of three roots and all cube
multipliers, not just units. A cube-free representative ensures that if
an integral pair sum equals d times a rational cube, that cube root is
integral. No row with prescribed classes can fail a test. The reported
ranks are from the rank tables in Elkies–Rogers, section 5, plus our
three independently saturated selected groups. Exactly 834 triples
are excluded and 135 pass these necessary checks. All twelve already
realized mixed third classes of rank22_third.json pass as controls.

The largest passing rank sum is 26, attained only by (1144421889,
349043376293530,137006962414679910), the ranks 7,9,10 case. This
maximum ranges only over the stated list of 17 classes. See
triad26-local.md for a separate all-places solubility proof for this
one prospective original-row surface. No resulting rational row,
nine-cell witness or impossibility proof is asserted.

Sources: N. Elkies and N. Rogers, Elliptic Curves x³+y³=k of High Rank,
https://arxiv.org/pdf/math/0403116, section 5. Class-2 calculation:
w14_cubic_trace/after10 (PURE_PRODUCTS_SHA256SUMS).
