# Two affine conjugate inputs on the fixed-eight family

On the two Pell branches of the fixed-eight packet take X=Mr+Lz+B and Y=Ms+Lz+B. The parent family supplies 1,r,z,s and c=8z+9. Put T=M(6z+9)+2(Lz+B) and V=M²(z²−1)+M(Lz+B)(6z+9)+(Lz+B)². Then X+Y=T, XY=V. The product of the two cubic values is the polynomial

    N(z)=∏(1+kT+k²V),    k in {1,8,8z+9}.

Its leading coefficient is 4096(M²+6ML+L²)³. When δ=M²+6ML+L² is a positive square, N has a rational quartic square approximation Q(z)/D with D>0 integer. The coefficients from z⁸ down to z⁴ determine Q successively. All calculations and square roots in this packet are exact.

Set R=D²N−Q², which has degree at most three. If R≠0, for all z above the recorded cutoff Q≥Q₄z⁴/2 and |R|<Q. Roots of R are included explicitly by a Cauchy bound on all of its roots. For z above the cutoff R is nonzero, so D²N cannot be another integer square within Q of Q². The script then directly tests the two cubic values at every remaining positive pair in both complete Pell orbits. This reasoning covers simultaneous squarehood at every positive Pell index for each tested section. One-coordinate results in the diagnostic output refer only to the enumerated finite portion.

## Results

* M=3,L=2 and all 8,193 integer shifts −4096≤B≤4096. Every octic had nonzero residual. The remaining 279,525 parameter cases gave 269,266 pairs with both candidate inputs positive. There was no square product and no independent additional square mark in this retained set. The largest cutoff was 6707742502914828131896302588770, and the largest tested Pell index was 20.
* Every rational B was tested for a polynomial-square identity for each of 73 primitive integer pairs M,L. Precisely, 1≤M≤128, −M≤L≤128, gcd(M,L)=1, 3M+L>0, and δ a positive square. For fixed M,L each coefficient of R/D² at z^k has degree at most 8−k in B by total degree and the triangular square-root recursion. Interpolation at nine rational arguments gives all four polynomials, with independent evaluation at −1 and 9. Their common rational zeros are obtained from their polynomial gcd. The sole identity is (M,L,B)=(1,0,0), reproducing the original marks. In particular, no rational shift B makes the (3,2) norm identically a square.
* The single shift B=−8939432 was chosen to reproduce the documented fifth input 666 at t=3771. The other input is 60332895. The first ordinate is exactly 259474339 and the companion is not a square. All 65 positive exceptional pairs for that fixed shift were checked. The original identity M=1 was recovered as a separate positive control. The source of the known fifth is https://mathoverflow.net/questions/511399 .
* For the 21 fibers with c≤10¹⁸ whose exact known input set through 10^160 is certified in ../deep.json, the M=3 pair is impossible for **every** integer B and L, regardless of input size. Its positive inputs would have fixed difference d=3(s−r). The product F(x)F(x+d) is a degree-six polynomial with square leading coefficient. The same Runge procedure with a cubic approximation gives a finite bound for the smaller x. The residual is always nonzero because the three distinct roots of F cannot form a finite set invariant under a nonzero translation. The computed largest upper bound for x+d had 125 decimal digits, below the existing 10^160 witness census. None of the 21 finite known sets contained two points of that separation. The original receipt hash is embedded in arbitrary-shift-21.json.

At other source parameters or with other choices of X,Y the original six-witness question remains open. No external claim or authorship of the four-input family follows from these searches.

## Replay

Use the preceding paired-inputs/multiplier.py helper and the fixed-eight deep.json receipt. The central search uses Python integers and fractions. SymPy is needed only for the identity test.

```sh
python -B affine.py 4096 3,2 > m3-l2.json
python -B identity.py 128 > identity-128.json
python -B control.py > control.json
python -B arbitrary_shift.py > arbitrary-shift-21.json
```
