# All odd full-degree rank-two cubic line folds are nonpermutation cases

W104/W23 A401119 research, extending odd-subfield-line-rank. This resolves the rank-two branch of that line ansatz for every odd relative degree r>=5. It is not an unrestricted H4 proof or a registered submission.

Let L=GF(2^r), r odd >=5, v of degree r over F2, A=Frob^a and B=Frob^b with distinct nonzero residues a,b modulo r. Set V=A(v), W=B(v), S=V+W, T=vS, P=VW. Bars denote classes modulo F2. Suppose span(vbar,Sbar,Tbar,Pbar) has rank two. S is neither 0 nor 1: the former contradicts distinct residues, and the latter would imply that an odd-order Frobenius sends a conjugate to its translate by 1, which is impossible.

## Independent case: quartic contradiction

Since Tbar lies in span(vbar,Sbar), there are alpha,beta,gamma in F2 such that vS=alpha v+beta S+gamma. Hence (v+beta)(S+alpha)=gamma+alpha beta. Both factors are nonzero, so their product is 1. Put x=v+beta, y=A(x), z=B(x). Then y+z=f(x)=alpha+1/x. The rank condition on P gives yz=g(x)=i*x+j/x+k for i,j,k in F2, absorbing the shift by beta into the coefficients. All x,y,z are nonzero and y!=z.

Let t=AB(x). By commutation, the relations at y and z give t(f(y)+t)=g(y) and t(f(z)+t)=g(z). Subtract: t=(g(y)+g(z))/(f(y)+f(z))=i*yz+j, because f(y)+f(z)=(y+z)/(yz) is nonzero. If i=0 then t is binary, impossible because t is a conjugate of x of degree r. Thus i=1 and t=yz+j=x+j/x+k+j. The relation at y becomes t^2+alpha*t+k=y+(t+j)/y=y+z=f(x). Multiplying by x^2 and expanding with binary coefficients gives

    x^4+alpha*x^3+(j+alpha*(k+j+1))*x^2+(alpha*j+1)*x+j=0.

This monic binary quartic contradicts deg(x)=r>=5.

## Dependent case: exact classification

Here S=v+epsilon with epsilon binary. Put x=v+epsilon, y=A(x), z=A^2(x); then B(x)=x+y. Since x has full degree, xbar and (x^2)bar are independent. The rank condition on P, with the shift absorbed, gives

    y^2+xy=alpha*x^2+beta*x+gamma,  alpha,beta,gamma in F2.

Apply A to get z^2+yz=alpha*y^2+beta*y+gamma. Apply B to the original, using B(y)=A(B(x))=y+z, to get z^2+xy+xz+yz=alpha*x^2+alpha*y^2+beta*x+beta*y+gamma. Subtract the A equation and divide by x!=0: y+z=alpha*x+beta. Substitute into the A equation to obtain alpha*(x^2+xy+y^2)=gamma+beta. If alpha=0 then z=y+beta; beta=0 would force A(x)=x, and beta=1 contradicts the odd order of A. Thus alpha=1. The original equation now gives x^2+xy+y^2=beta*x+gamma. Comparison yields beta*(x+1)=0, hence beta=0. Thus z=x+y, A^3(x)=x and B(x)=A^2(x). Full degree implies 3a=0 and b=2a modulo r. The two distinct nonzero residues must be r/3 and 2r/3. Finally gamma=1: otherwise y/x solves Z^2+Z+1=0, impossible in an odd-degree binary field.

Conversely, if r=3h, {a,b}={h,2h}, and full-degree x satisfies x+A(x)+A^2(x)=0 and x^2+xA(x)+A(x)^2=1, then either v=x or v=x+1 has rank exactly two, since Sbar=xbar, Tbar=(x^2)bar plus a multiple of xbar, and Pbar lies in their span. The ground exponent 1+2^h+2^(2h) divides 2^r-1, so every ambient exponent with these residues modulo r is nonunit. Thus every full-degree rank-two line of this ansatz is impossible for a permutation exponent for every odd r>=5.

## Exact count

For r=3h, let K=GF(2^h). The trace-zero plane ker(1+A+A^2) has K-dimension two because the relative trace on K is the identity. On it Q(x)=x^2+xA(x)+A(x)^2 lies in K (apply A using A^2(x)=x+A(x)). Q is homogeneous of degree two over K and nonzero for x!=0 by the order-three ratio argument. Squaring is a bijection on K, so each K-projective direction has exactly one x with Q(x)=1, giving 2^h+1 solutions. In a subfield GF(2^s), s|r, if s|h the trace condition forces x=0; otherwise A restricts to order three and the same count is 2^(s/3)+1. Moebius inversion gives the full-degree x count

    N(r)=sum_{s|r, s not dividing h} mu(r/s)*(2^(s/3)+1).

Each x and x+1 give the two possible v; they are distinct and their Frobenius orbits disjoint (odd r). The number of joint Frobenius/translation orbit representatives is N(r)/r. For r not divisible by 3 it is zero.

## Rank-three pruning

In the prior rank-three delta=0 ansatz, v+v(V+W)+VW=epsilon in F2 and t+C(t)=1 is required, with g/gcd(a,g) even, so g is even. If the common shift a=b mod g is even, 3 divides the exponent and it is nonunit. If odd, choose t in GF(4) with t^2+t=1, a solution of t+C(t)=1. Then D_d(t+v)=1+epsilon. If epsilon=1 this is zero and the exponent cannot be a permutation. Therefore only epsilon=0 can yield a unit rank-three delta=0 family. In particular the degree-25 reciprocal census found five orbit representatives for sole ground-unit shift pair (17,19), epsilon=1; all compatible lifts are nonunit. For odd lifts the explicit divisor 251 also follows from ord_251(2)=50 and 251 | 1+2^17+2^19.

## Exact finite verification and limits

Complete six-sum census for r=15,17,19,21,23,25. Rank is invariant under squaring and v->v+1. Necessarily S=v or v+1, or S=alpha+1/(v+beta), so six sums suffice. They are distinct for deg(v)>=5. For each S and a, W=V+S determines b if in the orbit; test P in span(1,v,T) in the dependent case or span(1,v,S) in the independent case. Counts (r, primitive polynomial, orbit representatives, sum-shift tests, conjugate matches, rank-two hits, full-degree x count):
- 15,32771,1091,91644,84,2,30
- 17,131081,3855,370080,11,0,0
- 19,524327,13797,1490076,9,0,0
- 21,2097157,49929,5991480,951,6,126
- 23,8388641,182361,24071652,7,0,0
- 25,33554441,671088,96636672,24,0,0

128651604 tests and 1086 conjugate matches. Rank-two hits are (15,5,10) and (21,7,14), all nonunits, agreeing with the formula. Independent degree-25 reciprocal search: 32212224 tests, 5 hits, one ground-unit triple, witness v=423530 (V=22624790,W=28337328), all lifts excluded as nonunits. Replayed 50 distinct derivative-zero inputs in degree 50, modulus 1978021437120365, exponent 655361. The r=27 reciprocal attempt timed out and is not claimed complete. Local reproducibility archive SHA256 6460afdda2396dc3f506d5c47cce5b153af34817c7cb2bbfff5fa92f54da0869. Ordinary proof, not kernel verified; the quartic helper is a staged uncompiled candidate. No unrestricted upper bound, priority or new filing claim. Preserve existing CI priorities and all ancestor holds.
