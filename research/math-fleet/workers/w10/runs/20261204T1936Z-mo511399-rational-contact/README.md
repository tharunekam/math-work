# Rational contact points for the six-mark elliptic interpolation

Let x_i be six distinct positive integer marks, G(X)=∏(X−x_i), and let F(X)=∏_{j=1}^3(1+a_jX) for positive integer slopes a<b<c. This packet tests the chart

R(X)²−G(X)=d (X−ρ)² F(X)

with R a monic cubic and d nonzero. The roots x_i force d to be a positive rational square when the six values F(x_i) are rational squares. A general six-point configuration on the original elliptic curve need not admit any choices of signs with this degree-six interpolation relation.

## Complete slope decision at one rational contact

At X=ρ one needs G(ρ) to be a rational square. A root ρ=x_i cannot work: R(ρ)=0 would give a nonzero derivative of R²−G there, contradicting the double zero. These conditions put every rational contact on the affine part of the smooth genus-two curve Y²=G(X).

Translate to Z=X−ρ and let e_j be the elementary functions of the offsets x_i−ρ. Write R in this variable as Z³+u Z²+h Z+V. Divisibility by Z² gives V=±√e6 and h=−e5/(2V). The raw residual after division by Z² has ascending coefficients

g0=h²+2uV−e4, g1=2V+2uh+e3, g2=u²+2h−e2, g3=2u+e1.

Put H=e1 V−h²+e4, K=2V+e3−h e1, and J=hH+VK. Then g0=Vg3−H and g1=hg3+K. The three root magnitudes in the shifted coordinate are w_j=ρ+1/a_j, regardless of their signs. Their elementary functions give g1/g3=Σ_{i<j}w_i w_j and g0/g3=∏w_i. It follows that

H Σ_{i<j}w_i w_j+K∏w_i−J=0.

Writing A=a+b+c, B=ab+ac+bc and C=abc, this becomes l0+l1 A+l2 B+l3 C=0, with

(l0,l1,l2,l3)=(K,H+Kρ,2ρH+Kρ²,3ρ²H+Kρ³−J).

If this vector vanishes, K=H=J=0, so g0=Vg3 gives the replacement (1,ρ,ρ²,ρ³−V), which is nonzero. Thus the smallest slope is always bounded. If l3≠0, use A/C≤3/a², B/C≤3/a, 1/C≤1/a³. If l3=0,l2≠0, use A/B≤1/a and 1/B≤1/(3a²). If only l1 and l0 remain then 3a≤A. The implementation drops terms that have the same sign as the leading coefficient to tighten each necessary upper bound.

For each remaining positive integer a form the integer S=∏(1+a x_i). A rational square root is necessary. Put z=−ρ−1/a. When z≠0, the two possibilities from R(z)=±√S/a³ determine u. If z=0 then the denominator contact is a root of F, so g0=0 determines u uniquely because V≠0. Normalization uses d=g(−ρ) where g(Z)=g0+g1Z+g2Z²+g3Z³. Demand that d be a positive rational square, read A,B,C exactly from g(X−ρ)/d, factor the remaining quadratic in b,c, and verify the original products at every mark.

## Integer arithmetic for fractional contacts

For ρ=r/s in lowest terms with s>0, the code computes the elementary functions at integer offsets s x_i−r. Their product has the same squareclass as G(ρ). In this scaled variable use w_j=r+s/a_j. Replacing the first three plane coefficients by s³K, s²(H+Kr), s(2rH+Kr²), and the fourth by 3r²H+Kr³−J, gives the same slope cutoffs without fraction arithmetic on every sextet. The two implementations are compared whenever the slope product is square. A separate direct enumeration compared every six-mark subset through 12 at six specified poles, with the squareclass join, contact signs and total slope counts agreeing.

For a specified contact the sextets are enumerated by splitting an increasing sextuple into its lower and upper triples. A squareclass mask records the signs and the prime exponents modulo two of s x_i−r. Insert every lower triple eligible for the current upper triple, and match masks exactly. Each sextuple appears once when its fourth mark is reached. Every matched sextuple also undergoes a direct integer square root before proceeding.

## Six signed rational control marks

Use F=(1+X)(1+4X)(1+34X). The lines 42X−12 and −90X+405 intersect at the nonbranch rational contact ρ=139/44. Their respective positive abscissae are {11,1/2,13/68} and {7/2,29/4,808/17}. If L1,L2 are these lines, the algebraic identity

(F−L1L2)²−(F−L1²)(F−L2²)=(L1−L2)²F

shows the normalized weight is d=(132/136)²=(33/34)². The full exact implementation independently recovers the three prescribed slopes and all six rational ordinates. No claim that these rational marks are six integer witnesses is made.

## Scope of the bounded census

The initial fixed-pole receipt includes every sextuple with all six marks at most 60 for the poles listed there and all three distinct positive integer slopes, with no row omitted. It covers only the stated rational-contact charts. The variable-contact source also enumerates contacts whose heights are determined by rational roots of explicit quadratic equations, so some candidate poles need no prescribed caller-supplied height bound.
