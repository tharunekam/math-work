# Fixed inputs on the affine regular pencils

Let a,b be distinct increasing positive-slope affine coefficients with c=a+b+abR, and suppose a second positive integral input M≠R gives a square identically. The proportionality argument in ThreeFixedInputs.md yields square root u/v=(k+1)/(k−1)>1 of R/M, in lowest terms, where 1+bM=k(1+aM). Thus M=mv², R=mu² and

    (u−v)b−(u+v)a=2/(mv).

An integral specialization forces mv dividing 2. Up to these three choices there are no other positive integral M,R on this affine regular construction. The product square roots at M,R are (1+bM)(1+umva) and (1+aR)(1+bR), respectively.

## The third fixed input and its Pell equation

There is exactly one other possible positive fixed input recurring for infinitely many integral coefficient parameters. It is h=mv(u+v)/2, provided it is an integer. To see necessity, consider the quartic (1+ax)(1+bx)(1+cx) in a at a fixed positive rational x. The two linear factors share a root only at x=M. Away from x=R, at a=−1/x the last factor vanishes only when b=0, which gives x=h. At b=−1/x it vanishes only when a=0, which gives the negative value −M/(k−1). The quadratic 1+cx has zero discriminant only at x=M: its discriminant divided by its nonzero linear factor x is a linear polynomial, and at M the factor is a square. With four distinct roots the square equation defines a nonsingular genus-one double cover. Siegel's theorem gives only finitely many integral a, after clearing fixed denominators. [Siegel's theorem for integral points](https://link.springer.com/article/10.1007/s00209-022-03030-7)

At h one has b h=k(1+ah) and

    (1+ah)(1+bh)(1+ch)=(1+ah)²(1+bh)(Rb−2u/v).

The last expression is square exactly when its last two factors have square product y². For the permitted choices of m,v both factors are integral. Expand the identity in HigherAffineInputs.lean, or complete the square, to obtain

    Z²−2v(u+v)y²=(2u+v)²,   Z=muv(u+v)b−v.

Check b=(Z+v)/(muv(u+v)) and a=((u−v)b−2/(mv))/(u+v) for positive integrality. Any positive solution with nonsquare 2v(u+v) lies in an infinite set on the same pencil: multiply by a suitable positive power of a norm-one Pell unit that is congruent to 1 in the two-dimensional integral quadratic ring modulo the fixed coefficient denominators. This preserves all required congruences, including the suborder if the radicand has a square factor.

## Two explicit infinite sequences of distinct triples of fixed inputs

* For each positive even t put u=2t²+1, v=m=1. The pair P=2u²−1,Q=2ut has P²−2(u+1)Q²=1. Let P_j be the rational part of (P+Q√(2(u+1)))^j, equivalently T_j(P) for the first-kind Chebyshev polynomial. Choose any sufficiently large positive odd j satisfying 2j≡t mod (t²+1). Such j form an infinite progression since t²+1 is odd. Set b=((2u+1)P_j+1)/(u(u+1)) and a=((u−1)b−2)/(u+1). Modulo u one has P_j≡−1, and modulo (u+1)² one has P_j≡1−4j²(u+1), using T_j(1)=1 and T'_j(1)=j². Thus b is integral and b≡−(2+4j²) mod (u+1). The remaining integrality condition follows from (u+1) dividing 2(1+4j²). The norm equation comes from Z=(2u+1)P_j. The fixed inputs are 1,t²+1,(2t²+1)². At t=2,j=1 one gets coefficients 27,34,74419 and fixed inputs 1,5,81.

* For each positive odd t put u=t²+2, v=2,m=1, w=u+2=t²+4. The element α=(u+t√w)/2 has norm one and lies in the order Z[(1+√w)/2]. Write P_j=(α^(2j)+α^(−2j))/2=T_j((u²−2)/2). Choose any sufficiently large positive odd j satisfying 4j≡t mod w. Then b=((u+1)P_j+1)/(uw), a=((u−2)b−1)/w. Since u+1 is even the numerator for b is integral. Modulo u one has P_j≡−1, while modulo w² one has P_j≡1−2j²w; denominators 2 are invertible for both. Hence b≡−(1+2j²)/2 mod w and w divides (u−2)b−1 because w divides 4j²+1. The two factors u,w are coprime. The integer (u+1)P_j is the first component of a norm-(u+1)² solution in Z[√w] obtained by scaling α^(2j) by u+1. This gives the required norm equation and fixed inputs 4,t²+4,(t²+2)². For instance the pencil with t=1 has the positive coefficients 890274,4451371,35666464132531, giving 4,5,9.

All sufficiently large allowed j give a,b,c positive and strictly increasing. The three fixed inputs in each displayed family are distinct.

## Finite affirmative searches

    node higher-affine-search.mjs

The file recomputes the receipt with Node.js BigInt. It checks all 1,798 admissible triples of parameters (u,v,m) with u≤1,200 and integral h. On each it enumerates every solution with 0<b≤10^200, using the squarefree part of D=2v(u+v), the coprime-convergent norm enumeration from switched-full-kernel.mjs, and exact reconstruction of both coefficients and of all three original products. For a square D it enumerates every signed positive factorization instead. In the continued-fraction case the norm is (2u+v)² and the bound is applied to Z=muv(u+v)b−v. This yields 474 models on 30 nonempty pencils. A separate direct residue-filtered scan of the first 262,144 admissible positive a in each pencil checks 471,334,912 parameter values and agrees on every point of overlap.

On all 340 models with u>2 the program checks every positive input through 1,048,576 plus signed group words in P_0,P_M,P_h, with all rational two-torsion translates, at the radii recorded in the receipt. It also checks the single signed combination vP_M−uP_R on all 474 models using outward-rounded integer endpoints throughout the real chord and tangent laws and exact original-product checks at each integer in the resulting interval. Here P_M and P_R both have positive ordinate. These combinations can have very large exact denominators. On the earlier u=2 pencil they recover all 134 expected moving inputs. On each of the other 340 models the resulting interval contains no integer. No additional positive input appeared within these searches. Further specializations and inputs at other heights remain open.

The combined native Lean workflow carries five new polynomial identities in HigherAffineInputs.lean and the seven prior identities in ThreeFixedInputs.lean. The source manifest pins both modules. The calculation above is independent of any native execution of that workflow.

## Eight full bounded intervals

Separate continued-fraction checks recover exactly the three prescribed inputs on the four smallest new models throughout 1≤x≤10^1000 and on the next four throughout 1≤x≤10^250. The seeds are independently verified in the affirmative executable. For each group run the archived switched solver with its input file and matching bound:

    node switched-full-kernel.mjs higher-affine-kernel-inputs-1000.json 1000
    node switched-full-kernel.mjs higher-affine-kernel-inputs-250.json 250

The stored per-model receipt permits direct comparison of the individual classes and outputs. Counts in a combined group are sums of the individual counts except for maximum class size.
