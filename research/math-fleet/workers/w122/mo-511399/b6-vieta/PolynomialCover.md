# Polynomial solutions for the two-factor B6 family

Write (c=576b^3+432b^2+105b+8) and (F_b(x)=(bx+1)(cx+1)). Every solution (x,y) in the polynomial ring over the rationals to (y^2=F_b(x)) comes from one of 14 representatives. The file representatives.json lists all 13 nonzero representatives together with a square root. The remaining representative is (x=0,y=1). These are polynomial identities in the parameter. A numerical specialization may have additional solutions.

## The degree-nine unit

Set (D=4bc). The coefficient arrays U,V in the receipt are in ascending powers of b. Polynomial convolution gives (U^2-DV^2=64). Use the norm-one unit (t=(U+V\sqrt D)/8). The verifier checks the norm in exact rational arithmetic. One way to find it starts with the series for the square root of D with leading term (48b^2). A degree-seven multiplier kills the first eight coefficients of negative degree. Clearing denominators yields U and V.

For an explanation of the degree nine, set (q=4b+1). The quartic (z^2=(q-1)(36q^3-3q-1)) becomes
(Y^2=X^3+105X^2+3456X+36864)
under (X=32/(q-1), Y=32z/(q-1)^2). The infinities are the points (P=(0,192)) and its inverse. Direct chord addition gives (2P=(-24,24),3P=(-32,32),4P=(-48,48),5P=(-48,-48)). Thus P and the difference of the two infinities have order nine.

## Reduction and exact enumeration

Put (S=2bcx+b+c) and β=(S+y\sqrt D). Multiplication of β by (t^{2j}), for any integer j, gives another polynomial solution. Indeed (t^2=(2(U/8)^2-1)+2(U/8)(V/8)\sqrt D). Its rational part is 1 modulo (2bc), and the same holds for its inverse. Hence the rational part of every transformed β is (b+c) modulo (2bc). Its norm is always ((c-b)^2).

Embedding β at the two infinities gives integer pole orders whose sum is six, the degree of its norm. The unit t has orders 9 and -9. Choose j to put the first order of β(t^{2j}) in the integer interval [-5,12]. The other order is then at most 11. Consequently the rational part S has degree at most twelve, and x has degree at most eight. If S has degree at most three, the formula for S forces x=0.

Take a nonzero reduced solution, put (h=\deg S), and choose the sign of y so that (S-y\sqrt D) has order (6-h) at infinity. Its coefficients from degree h down to degree (7-h) vanish. Here (4\le h\le12), x has degree (h-4), and y has degree (h-2). These conditions are linear in their coefficients.

The differences factor as (c-b=8(4b+1)(6b+1)(3b+1)). At each root r, the two branches of the square root are unramified and take the values (2r,-2r). The orders of vanishing of the two conjugates of β sum to two. If both vanish once, impose (S(r)=y(r)=0). If one vanishes twice, impose the vanishing of its value and its derivative. The derivative of the branch of the square root taking value (2r) equals (1+c'(r)). This gives three linear alternatives at each of three roots.

The entrypoint solves nine times 27 linear systems over the rationals by exact elimination. It finds 13 solutions of the asserted degree. Each passes an independent coefficient check of (y^2=(bx+1)(cx+1)). Their degrees are 0,0,1,2,3,3,4,5,5,6,6,7,8. Together with zero their finite valuation patterns comprise all 14 patterns up to simultaneous conjugation.

## The square condition at first coefficient eight

The only polynomial x over the rationals for which both (8x+1) and (F_b(x)) are squares are 0,3,6. For a nonzero representative of degree d with leading coefficient L, the leading terms of the two branches of β are (4bcx) and ((c-b)^2/(4bcx)). Reconstructing x after a nontrivial unit shift divides the dominant branch by (4bc), and the unit factor is a square in the Laurent field. Thus the parity of every positive translated degree equals the parity of d, and its leading coefficient has squareclass L. The representative zero has two branches of degree three, so all its nonconstant translates have odd degree. A reduced representative at degree eight may translate to another polynomial of degree eight; the same leading-term argument holds.

Inspecting the recorded leading coefficients leaves just the degree-eight representative with constant term 253 after requiring even degree and square leading coefficient of (8x). The constant representatives themselves are tested separately. At (b=3) modulo 7, V vanishes and the degree-eight representative has residue 2. The unit (t^2) specializes to 1. Since (4bc) is nonzero at this residue, every translate also has residue 2, contradicting the square condition (8x+1=3\pmod7). A rational-polynomial square of a polynomial with denominators powers of two reduces to a square modulo 7 by Gauss's lemma. The remaining constant inputs satisfy the two conditions directly.

For every positive even specialization b there are integral positive unit steps. If four divides b, (U/8) is an integer and three doublings show (t^8=z+w\sqrt D) has integral coefficients. If (b=2\pmod4), then (h=U/4) is odd, and (t^3) has coefficients (z=(h^3-3h)/2, w=(h^2-1)V/8), both integral. In either case multiplication by the square of this positive unit sends any nonnegative solution with positive root to
(x'=(2z^2-1)x+4w^2(b+c)+4zwy),
(y'=2zw(2bcx+b+c)+(2z^2-1)y).
The transformed input is integral and strictly increases.
