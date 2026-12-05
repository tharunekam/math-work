# Folded derivatives that are quotients of additive polynomials

Over the algebraic closure of the binary field, let D_d(X)=(X+1)^d+X^d, and define P_d by D_d(X)=P_d(X²+X). The polynomial exists uniquely since this is the invariant ring of X↦X+1. For odd d≥3, P_d has degree (d−1)/2 and P′_d(0)=1.

## Classification under projective changes of both coordinates

For odd d≥3, the following are equivalent.

1. There are invertible fractional linear transformations of source and target that transform P_d into A/B, with A and B nonzero additive polynomials over the algebraic closure.
2. Either d=2^j+1 or d=2^j−1 for a positive integer j.

An additive polynomial here is a sum of scalar multiples of the powers Z^(2^i), with zero constant term. The statement concerns equality of rational functions over the algebraic closure.

First suppose d has at least three nonzero binary digits. We show P_d admits no nonidentity translation as a geometric deck transformation. If c is a period, choose a with a²+a=c. The identity P_d(Z+c)=P_d(Z) gives
```
(X+a+1)^d+(X+a)^d+(X+1)^d+X^d=0.
```
Write S for the bit positions of d, including position 0. For distinct i,j∈S, the coefficient of X^(d−2^i−2^j) is a^(2^i)+a^(2^j), by the binary product expansion. Hence a^(2^i)=a for every i∈S. Removing three distinct positions gives coefficient (a+1)^3+a³+1=a²+a=c. It too vanishes. This proves the assertion.

Suppose now that A/B represents P_d after the stated changes of variables. The rational function is separable since P′_d(0)=1. At least one of A,B has nonzero linear coefficient, since otherwise the quotient is a rational square. Every common nonzero root w of A,B gives a nonidentity deck translation Z↦Z+w of order two. Transported to the source of P_d, it must preserve ∞ because the polynomial has precisely that pole. An affine transformation of order two in characteristic two is a nonzero translation. The preceding coefficient argument rules this out when the binary weight is at least three. Therefore 0 is the only common root, and it is simple for at least one of A,B, giving gcd(A,B)=Z up to a constant. The reduced degree of A/B is 2^J−1, where 2^J=max(deg A,deg B). Since degree is invariant under these changes, d=2^(J+1)−1. In binary weight two every odd d is already 2^j+1.

Conversely, put L_j(Z)=Z+Z²+⋯+Z^(2^(j−1)). The telescoping identity L_j(X²+X)=X^(2^j)+X gives P_(2^j+1)=1+L_j, hence 1+P_(2^j+1)=L_j²/L_j. For d=2^j−1 it gives Z P_d(Z)=L_j(Z), by multiplying the ordinary derivative by X(X+1). This proves the converse. The narrower condition that ZP_d itself is additive singles out exactly the Mersenne exponents by its leading degree (d+1)/2.

## An elementary route to the known Mersenne bound

For d=2^j−1, the identity ZP_d=L_j puts the nonzero tags u in the fibre y into the additive space L_j(u)=yu. An equal-output pair of distinct nonzero tags u,v therefore supplies the third tag u+v. In full-field input coordinates the six inputs are x,x+1,w,w+1,x+w,x+w+1, where u=x²+x and v=w²+w.

Take j odd ≥3 and T=d−3. The plane curve
```
Q(X,W) = (D_d(X)+D_d(W))/((X+W)(X+W+1))
```
has degree T. If ω²+ω=1, the point (0,ω) lies on Q: d≡1 mod3 and both derivatives equal 1. Its X partial derivative is nonzero, since D′_d(0)=1 and its denominator is nonzero. Hence the unique geometric irreducible component through the point is defined over F4. No line among X,W,X+W taking values 0 or 1 is this component. For the four horizontal and vertical lines this follows because D_d is nonconstant; for the two removed diagonal factors it follows from D′_d not being identically zero. The line at infinity is also excluded. Each line removes at most T geometric points of the smooth projective normalization, by pulling back its intersection divisor. The curve has genus at most (T−1)(T−2)/2. Over F_q, q=2^n for even n, Hasse–Weil consequently gives a six-input fibre as soon as
```
q+1 > (T−1)(T−2)√q + 7T.
```
In particular √q≥(T−1)(T−2)+7 suffices, and any even n≥4j suffices. If j is even then 3 divides d, already preventing a permutation in every even dimension.

Aubry and Rodier had already obtained the same plane-genus inequality and a stronger field-of-definition statement in Proposition 8 and Theorem 9 of *Differentially 4-uniform functions*. Their convenient published criterion is 5≤d<q^(1/4)+4.6. Blondeau, Canteaut and Charpin subsequently analyzed the full differential spectrum via linearized equations, including a reflection in the run length. The smooth point argument above records how the known exclusion follows from the folded quotient classification using only the even fields relevant here.

- Y. Aubry and F. Rodier, [Differentially 4-uniform functions](https://arxiv.org/abs/0907.1734), Proposition 8 and Theorem 9.
- C. Blondeau, A. Canteaut and P. Charpin, [Differential Properties of x↦x^(2^t−1)](https://www.rocq.inria.fr/secret/Anne.Canteaut/Publications/Blondeau_Canteaut_Charpin11.pdf), IEEE Transactions on Information Theory 57 (2011), 8127–8137.
