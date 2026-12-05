# Complete sextic classification, including odd ground degrees

Let Q=2^g, g≥1, q=Q³. In GF(Q⁶) consider the two normalized permutation exponents d which are one modulo q+1 and −Q or −Q² modulo q−1. They are inverse permutations. Both have differential uniformity four when g=1. Both have differential uniformity at least six for every g≥2.

The even-g construction in ALL-EVEN-SEXTIC.md splits its cubic eigenspaces over the ground field. The following cyclic cubic works also for odd g, and gives the two exceptional dimension-six powers exactly.

## A cyclic cubic with rational coefficients

Over k=GF(Q), consider a parameter s outside 0,1 and the roots of P=s²+s+1, and write δ=s+1. Form
```
t³+P t+δ P=0.
```
Whenever this polynomial is irreducible over k, let a=(s/P)t in K=GF(Q³). Set C=s/P, B=sδ/P, and b=(a²+C a)/B. The other two conjugates of a are b and a+b; either b=a^Q or b=a^(Q²). Indeed
```
a³+(s²/P)a+s³δ/P²=0,
a²=C a+B b,        b²=C b+B(a+b).
```
The second relation follows by substituting the cubic into the expression defining b; here C²+BC+B²=s²/P. Thus the rational operation v↦(v²+C v)/B takes a to b, b to a+b, and a+b back to a. No two coincide, since a fixed nonzero v would equal B+C in k. The expressions satisfy the same cubic, for example by applying this three-term cycle and eliminating its successor. This also exhibits the cyclic group of order three in the function field over k(s).

In particular (s+1)a²+s b+b²=0 follows by substitution. In the notation of the earlier proof, either the indicated squared exponent or its inverse orientation has
```
F(a+z)=(a²+z²)(b²+s b+n)/D(n),
D(n)=N_{K/k}(a²+s a+n),
```
where z in GF(Q²) has trace s and norm n. Indeed 2d=2−(q+1)(1+Q^j) modulo Q⁶−1 for ground shift j=1 or 2; the missing conjugate of N(a+z) supplies b with the other shift. The cubic minimal polynomial for a has trace zero, second elementary coefficient s²/P and norm s³δ/P². The second elementary coefficient of the three conjugates of a²+s a is consequently
```
(s²/P)² + s·(s³δ/P²) + s²·(s²/P)=s⁴δ²/P².
```
The cross term uses the zero trace and the product of all three conjugates. Thus D(n)=D(n+δ) and existence of z follow from exactly the two trace conditions
```
Tr(f)=0,      Tr(h)=1,
f=(s+1)/P,    h=1/s+s/P.
```
The calculations n=δu, u²+u=1+s⁴/P² and Tr(n/s²)=Tr(h) hold in either parity of g. The derivative belongs to GF(Q²) and its three conjugate pairs supply six inputs. Inverting the permutation gives the same bound for the other orientation.

## A point count with no parity restriction

The smooth projective curve C of the cyclic cubic above maps to the s-line with degree three. Over an algebraic closure of k the equation is Eisenstein at each root of P, proving geometric irreducibility and total tame ramification at those two points. The nonzero discriminant away from δP=0 shows no ramification there. At s=1 the root zero is simple, so one point and then, by Galois symmetry, all points are unramified. At infinity substitute t=s v: the reduced cubic v³+v+1 is separable. Riemann–Hurwitz now gives genus zero. The displayed cyclic action is defined over k. At an unramified rational s whose cubic is separable, the fibre therefore has either three rational points or an irreducible cubic, since Frobenius acts by translations of a cyclic group of order three.

Remove the five geometric s-values 0,1,∞ and the roots of P. On the remaining s-line let H be the number of rational s satisfying both trace conditions, and on C let J count their allowed rational preimages. Then I=H−J/3 counts exactly the irreducible good fibres. The three double covers associated to f, h and f+h on the s-line have genera 1,2,2: at the two roots of P each has a simple pole, and h and f+h also have a simple pole at zero. On the cubic curve the respective genera are 3,6,6 by the orders three at the ramification points and the three simple poles above zero as appropriate. This is the odd-pole Artin–Schreier genus formula. It also proves geometric connectedness of the double covers.

The complete nonpole character sums have absolute value at most twice the relevant genus times √Q, by Hasse–Weil; each rational pole contributes exactly one point to its double cover. Using the product indicator (1+χ(f))(1−χ(h)) for χ(v)=(−1)^Tr(v), the omitted rational arguments number at most five downstairs, eleven upstairs. As both compact bases have Q+1 rational points, this gives
```
4H ≥ Q+1−20−10√Q,
4J ≤ Q+1+33+30√Q,
12I ≥ 2Q−91−60√Q.
```
The last quantity is positive from Q=1024 onward. This establishes existence for every g≥10 without a ground-field cube-root assumption.

## Explicit small fields and the exact exception

For each g=2 through 9, degree{6g}-binary.json supplies six original inputs for both exact CRT exponents. The binary-polynomial verifier checks all 96 original inputs across these eight dimensions and independently establishes irreducibility of every modulus. The dimension-18 direct enumeration gives exact uniformity ten. For g=1 the powers are 19 and 10 modulo 63; the latter is the Frobenius conjugate of the Gold power 5 and the former its compositional inverse. The exact direct enumerator checks both have maximum four in GF(64).

## Excluding every ground Frobenius shift whose order has a factor three

Suppose q=2^m, d=1 modulo q+1, and d=−2^k modulo q−1. Write b=gcd(m,k) and L=m/b. If b≥2 and L is odd and divisible by three, restrict the original permutation to GF(2^(6b)). The half-degree 3b divides m with odd quotient. Thus 2^(3b)+1 divides q+1 and the same unit-circle condition holds upon restriction. On the smaller ground group k/b is coprime to L and hence equals one or two modulo three. Its exponent is exactly one of the two excluded sextic powers. Consequently the larger permutation has differential uniformity at least six.

For every even m the elementary norm obstruction already forces L odd. Therefore a four-uniform power with inverse ground restriction and dyadic unit-circle restriction must have gcd(L,6)=1. If the odd part of m is a power of three, the inverse is the sole qualifying orbit. This includes all m=2^a 3^b with positive a and b≥0. Starting from the full degree-48 census, an entire quadratic ladder follows: at every dimension 48·2^j with j≥1, inverse is unique among those powers required to act as a Frobenius on each successive outer unit circle between dimensions 48 and 48·2^j. The unit-circle Frobenius shifts may be independent from level to level.
