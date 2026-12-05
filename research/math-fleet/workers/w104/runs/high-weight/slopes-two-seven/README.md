# Two further exclusions in odd half-degree

Let m be odd, Q=2^m, K=GF(Q), and L=GF(Q²). The normalized derivative x↦f(x+1)+f(x) takes one value at six different inputs in each of these families.

| f(x) | Half-degrees covered | Torus residue after normalization |
|---|---|---|
| x^(Q−3) | Every odd m≥7 | Its inverse Frobenius rotation has base residue −1 and torus residue −2. |
| x^(3Q−4) | Every odd m≥5 | Base residue −1 and torus residue −7. |

Here a torus residue is the exponent modulo Q+1 and a base residue is the exponent modulo Q−1. The first power has residues (−2,−4), so rotating back by the inverse of 2 gives (−1,−2). The hypotheses cover units in both cases: 2 is a unit modulo Q±1, and the order of 2 modulo 7 is odd, so 7 never divides Q+1. For the first family at m=3 and m=5 the exact normalized maximum is four. The power permutes L, and scaling any nonzero increment to one proves the same value for differential uniformity. A Frobenius rotation preserves derivative counts, and the derivative equation for a permutation interchanges input and output increments under compositional inversion. Thus the same exclusion applies to the corresponding rotations and inverse orbits.

## Equations in two binary coordinates

Write x=A+tω, where ω²+ω+1=0 and A,t lie in K. Write y=x^Q=x+t, u=x²+x and h=t²+t. Then u=Z+hω, with Z=A²+A+t². Its conjugate is U=u+h. On x outside {0,1}, the equations for a common derivative output b are

| Power | Rational function f(x) | Cleared derivative equation |
|---|---|---|
| Q−3 | y/x³ | b u³ = (t+1)u+t |
| 3Q−4 | y³/x⁴ | b u⁴ = u³+h u²+t²u+t³ |

Indeed the first numerator is y(x+1)³+(y+1)x³=(t+1)u+t. The second is y³(x+1)⁴+(y+1)³x⁴. Substituting y=x+t and u=x²+x gives the displayed quartic equation. Both equations are polynomial identities in characteristic two. A separate Lean file verifies the second numerator, its Jacobian numerator, and its resultant specialization.

Restrict b to r+ω with r in K; its conjugate is c=r+ω+1. Over GF(2), separating the two ω-coefficients of each displayed equation gives two equations in A,t,r. Use three input pairs (A_i,t_i) with a common r, giving six equations in affine seven-space. Their total degrees are bounded by B=7 and B=9 respectively. Separating coefficients keeps both equations after extension to the algebraic closure, where the quadratic algebra splits.

## Absolute component over the binary field

In the split coordinates let f_t(u) denote the indicated equation moved to the left, and g_t(u) the conjugate equation with u replaced by u+h and b by c. At t=1 either pair differs by u^k with k=3 or 4 and f_1(0)=1. Both leading coefficients b and c cannot vanish. Thus the polynomials have no common projective root at t=1. Their resultant is a nonzero polynomial in t, including after any fixed specialization of r. Its degree in t is at most 3(1+6)=21 or 4(3+8)=44, by the Sylvester determinant. For fixed t, f_t is nonzero: if its leading coefficient vanishes, its lower terms cannot all vanish. Hence t, u, and A have successively finitely many values. Every positive-dimensional component dominates the r-line and is a curve.

The finite constants of such a curve have no prime divisor in their extension degree exceeding the resultant degree bound. Over GF(4)(r) take all roots of the resultant, all roots of the cubics or quartics over these roots, then all roots of A²+A=u+hω+t². In separable closures the corresponding Galois group orders have prime factors at most 21 or 44: at each stage a splitting field for a polynomial of degree d embeds its Galois group in a symmetric group on at most d letters. Taking all conjugates and composita preserves the prime bound. For possible inseparability, first extend the base to its perfect closure, which does not change its finite constants. Adjoining ω adds only a factor two. The coordinate field of each arithmetic component embeds in this tower after adjoining ω, since each of its three generic inputs satisfies these equations.

The witness table includes a point on the triple curve at m=23 for the first power and m=47 for the second. The verifier evaluates the original powers at all six inputs. In each case b=r+ω, all three t_i are nonzero and distinct, and the point is smooth. For the first power use coordinates u,t, with invertible Jacobian for (A,t)↦(u,t). The two outputs are

    b=(t+1)/u²+t/u³,     c=(t+1)/U²+t/U³,     U=u+h.

The determinant of their derivatives with respect to u,t, multiplied by u⁴U⁴, is t[U²+U+u²+u+t]=t⁵. For the second power the outputs in x,y coordinates are y³/x⁴+(y+1)³/(x+1)⁴ and its swap. Their Jacobian is antidiagonal. Its entries are (y+x²)²/[x⁴(x+1)⁴] and the swapped expression. Both are nonzero on all three tabulated representatives, as the replay checks. The full six-equation Jacobian has a nonsingular minor consisting of the three two-variable blocks. Clearing the invertible denominators preserves its rank. The point has local dimension one and lies on a unique irreducible arithmetic component.

At a smooth closed point the finite constants of that component inject into its residue field (use the normalization at the point). Their degree thus divides 23 or 47 and, by the tower, is coprime to that prime. The constants are GF(2). Over this perfect ground field the component is geometrically integral.

## All degrees and finite certificates

Affine Bézout bounds the degree of the component by δ=B⁶. Generic birational projection of a projective integral curve to a plane bounds the genus of its smooth normalization by (δ−1)(δ−2)/2. Hasse–Weil gives at least Q+1−(δ−1)(δ−2)√Q points on that normalization. Remove the hyperplane at infinity, the three t_i=0, and the three t_i=t_j. None contains the component by the chosen smooth point. Their pullbacks therefore remove at most 7δ points, counting all branches over infinity and singular points. For B=7 and m odd ≥69, and for B=9 and m odd ≥77, √Q>δ²+8. Consequently the ample lower bound exceeds 7δ. Each remaining rational point gives three distinct pairs {x_i,x_i+1}, no poles, and the common output r+ω outside K.

The table and independent checker cover all smaller half-degrees by direct power evaluation and subfield restriction. If s divides odd m then m/s is odd, so 2^m≡2^s modulo 2^(2s)−1. Each table witness at degree s therefore remains a witness in L, including the condition that the output lies outside K by gcd(m,2s)=s. For the first family, which has the genuine exception m=5, the table includes direct witnesses at 15,25 and 45 in addition to the prime and other pure-power cases. The checker separately enumerates every input at m=3,5 for the first power.

Run `python3 verify.py` from this directory. Fields are represented by their listed irreducible binary modulus and the basis 1,ω above. The lower m bits of a packed field element represent A and the upper m bits represent t. The checker verifies irreducibility, six power evaluations per row, the two smooth witnesses, numerical point bounds, and the finite divisor cover. Its checks use the Python standard library. Only the displayed algebraic lemmas are currently formalized in Lean; the curve argument is a written mathematical proof.

[Witness table](witnesses.csv) · [Independent checker](verify.py) · [Replay](replay.txt) · [Lean algebra](../SlopeSevenDerivative.lean) · [Lean receipt](../SlopeSevenDerivative-receipt.json)

W23 already treated slope two for m≥6 and slope seven for even half-degrees. The odd slope-two argument here gives a separate verification. The odd slope-seven argument covers the other parity. [W23 slope two](../../../../w23/runs/20261204-a401119/inverse-index/QMINUS3-COMPLETE.md) · [W23 slope seven](../../../../w23/runs/20261204-a401119/notes/SLOPE-SEVEN-HASSE-WEIL.md)
