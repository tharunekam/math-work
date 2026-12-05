# The power x^(7−q) is excluded in every half-degree m ≥ 6

Let q=2^m, K=GF(q), L=GF(q²). The signed exponent is interpreted modulo q²−1 with its positive representative and F(0)=0. When m is even, 3 divides both 7−q and q²−1. When m is odd and m≥7, some additive derivative of F(x)=x^(7−q) has at least six distinct inputs. This also excludes the q-Frobenius conjugate exponent 7q−1. The small half-degree 5 is outside the registered range.

## A fixed-degree curve

For odd m, choose ω²+ω+1=0, so ω^q=ω+1 and ω^8=ω+1. On L* write F(x)=x^8/N(x). Let x=t(z+ω) with t,z in K and t outside {0,1}. Set n=N(x)=t²(z²+z+1), c=t+1, u=n+c=N(x+1). Then
```
D(x)=F(x+1)+F(x)=(c x^8+n)/(nu).
```
Write the target as r+ω. Equality of ω coefficients gives nu=c t^8. The real coefficient then gives z^8=r+1+1/u. Writing b=n/c puts the first condition into c(b²+b)=(c+1)^8. The two n-roots n,n+c correspond to x,x+1.

Set A=r²+r+1 and v=t^8. The norm equation, after taking eighth powers and substituting for z^8, is n^8=v²(A+u^(−2)+u^(−1)). From n²=cn+cv we have n^8=c^7 n+c^7 v+c^6 v²+c^4 v^4. Since 1/u=n/(cv), the right-hand side of the norm equation is v² A+(1+v)n/c+v/c. The coefficient of n is c^7 because v=(c+1)^8. Cancelling and simplifying gives
```
A=c^20+c^6+c^4+c^(−1),
P_r(c)=c^21+c^7+c^5+A c+1=0.
```
For example, before cancelling the factor v² the constant numerator multiplied by c is c^8 v+c^7 v²+c^5 v^4+v, and c^8+1=v. Each step reverses when c≠0,1. In particular given c,b satisfying both displayed polynomial conditions, n=cb and u=n+c are nonzero. Recover z as the unique eighth root of r+1+1/u. The reversed norm equation gives n=t²(z²+z+1), and the original derivative equals r+ω. Three distinct c give three disjoint input pairs because the relative trace of x is c+1.

## Descent from a prime degree

Over the affine r-line in characteristic two, P_r is monic and P_r+cP'_r=1, hence its degree-21 root cover is finite étale and c is a unit there. Over that cover the monic Artin–Schreier equation b²+b=(c+1)^8/c gives a finite étale double cover. Take three ordered copies over r and require the three c coordinates to be distinct. Removing the diagonals in this finite étale product picks out an open-and-closed union of components. Remove c_i=1 when reconstructing actual inputs.

The first data row of witnesses.txt gives a point of this triple cover over GF(2^23). The independent verifier checks its three distinct c, all cover equations and the six underlying input values. Finite étaleness gives a unique geometric component through the point. Frobenius^23 fixes that component. The normal closure of the function-field extensions lies in the splitting field of P_r followed by adjoining the Artin–Schreier lifts of its 21 roots. Its group order divides 21! times a power of 2. The permutation action on the geometric components factors through its constant-field quotient (equivalently, use arithmetic and geometric monodromy on ordered triples). Its order is coprime to 23. The orbit length divides both 23 and this order, so the component is absolutely irreducible over GF(2).

Its ordinary projective degree is at most δ=(21·8)^3=4,741,632 by Bézout on the six defining equations in seven affine variables. Its normalized projective genus is at most (δ−1)(δ−2)/2. The hyperplane at infinity, three hyperplanes c_i=1 and three pairwise diagonals contain at most 7δ branches of the normalization in total. None contains the component, as witnessed by the degree-23 point. All finite affine points on it are smooth. Hasse–Weil therefore gives at least
```
q+1−(δ−1)(δ−2)√q−7δ
```
usable points, positive for q≥δ^4. Since 2^89≥δ^4, every odd m≥89 contributes a six-input fibre.

## Finite verification and reproducibility

The packet covers each odd m from 7 through 91. The 40 rows in witnesses.txt give three distinct trace-one pairs recovered via the curve. The three small rows in small.txt give unrestricted derivative witnesses for m=7,9,11. The prime-23 row uses modulus X^23+X^5+1, target r=0x5bc9a5 and c values 0x11acf5, 0x341b4d and 0x7645f8. All field elements in witnesses.txt after the first two columns except the fourth (trial) are written in hexadecimal. An input A+tω is packed as A+2^m t.

Run `python3 verify.py`. This uses only integer polynomial arithmetic, checks each base modulus for irreducibility, verifies the auxiliary equations, then evaluates both original positive-representative powers on each of the 258 inputs. Discovery can be reproduced on a PCLMUL-capable CPU using `g++ -O3 -std=c++17 -mpclmul search.cpp -o search`, `./search < inputs.txt` and `python3 small.py`. The data table inputs.txt includes every modulus. The mathematical descent and Hasse–Weil argument are written proofs, independent of the computational search except for the single specified degree-23 point. This packet does not assert a Lean proof of the registered count.
