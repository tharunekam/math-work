# Fixed integral inputs on symmetric twisted Pell rotations

Take coprime integers 0<A<B, a positive integer s, Δ=B−A, and δ the positive squarefree part of (1+As)(1+Bs). Let D=ABδ and Z=√[δ(1+As)(1+Bs)]. For any positive integral solution n²−Dt²=1 put

$$X_\pm=s+δ(A+B+2ABs)t²\pm2ntZ.$$

The factors satisfy 1+AX±=(n√(1+As)±At√δ√(1+Bs))², and correspondingly with A,B interchanged. Their signed cross-products in the two symmetric inputs give the two third coefficients

$$ C_+=\frac{δBΔ²t²−Δ}{1+Bs},\qquad C_-=\frac{δAΔ²t²+Δ}{1+As}.$$

Indeed the signed products are L=1+As+AδΔt² and M=BδΔt²−(1+Bs). Thus K=BL−AM=A+B+2ABs and (M−L)²−Δ²X₊X₋=4(1+As)(1+Bs). Substitution into the two-input rotation formula gives the displayed coefficients. Direct backsubstitution yields rational squares for the cubic at both inputs. If C=P/S in lowest terms, the primitive coefficients are SA,SB,P. Both positive inputs are retained precisely when S divides both X±. Every coefficient pair can first be reduced to coprime terms by scaling the source inputs.

**Theorem.** Suppose that, for infinitely many positive integral norm-one units, a fixed positive integer is an input on the primitive triple and both X± are retained as positive integer inputs. Then B=A+1 and both 1+As and 1+Bs are individually squares. In particular this symmetric construction has no recurring fixed positive integer mark in its genuinely twisted sector.

The denominators of C± divide 1+Bs or 1+As, respectively. Pass to an infinite subsequence with fixed branch and denominator S. Let x be the fixed raw input, a positive multiple of S. Along this subsequence its cubic gives a rational ordinate with fixed bounded denominator on the intersection of the norm equation n²=1+Dt² with Y²=α+βt², up to fixed denominator clearing. Here β is positive and α,β are rational constants. If α is nonzero and the quadratics have disjoint roots, the four-sheeted fiber product over t has four distinct branch values of index two, with two ramified preimages at each. It is geometrically connected because independent square classes remain after adjoining algebraic constants. Riemann–Hurwitz gives genus one. After clearing the fixed denominators, Siegel's theorem gives only finitely many integral t. Thus α=0 or α+βt² is proportional to 1+Dt². For C− the two possible x are −(1+As)/Δ and −B(1+As)/(AΔ), both negative. For C+ the two values are h=(1+Bs)/Δ and Ah/B. For the latter to be an integer would force B to divide A(1+Bs), impossible. Consequently h is an integer and S divides h. At x=h the square condition is equivalent to (1+Bs)(1+Bh) square.

Put q=h−s=(1+As)/Δ>0. We have Bq=1+Ah, so (q,h)=1. The squarefree class is δ=sf(hq) and Z=Δ√(δhq). The third coefficient equals (δBΔt²−1)/h. For each prime p|h dividing δ or t, its reduced denominator is divisible by p, whereas X±≡s mod p. For p|δ the integer √(δhq) is divisible by p. Also p∤s since (q,h)=1. This contradicts integrality of the normalized marked inputs. Thus (δt,h)=1. It follows that h=r² and q=δm² with (r,m)=1, r>m. Write L=Bδ. Then Lm²−Ar²=1, L>A and gcd(A,L)=1.

Let u+v√(AL) be the fundamental positive integral norm-one unit. A qualifying t is a multiple of v, so (v,r)=1. In the integer Pell group,

$$(u+v\sqrt{AL})^j=2Lm²−1+2rm\sqrt{AL}.$$

Write T_i,U_i for the Chebyshev polynomials of the first and second kinds and set U₋₁=0. If j=2k, the identity T₂ₖ−1=2(u²−1)Uₖ₋₁² gives r²=L v² Uₖ₋₁². Thus L=b²>1 and Tₖ(u)=bm, by the positive square root of (T₂ₖ+1)/2. At any prime of b, u²≡1, so Tₖ(u)≡±1, a contradiction.

For j=2k+1 put P=Uₖ(u)+Uₖ₋₁(u) and Q=Uₖ(u)−Uₖ₋₁(u). Both are positive odd integers, including j=1. The standard Chebyshev factorizations give

$$u−1=2A(r/P)^2,\qquad u+1=2L(m/Q)^2,\qquad v=2(r/P)(m/Q).$$

If p divides the denominator of r/P, it is odd and divides A and P. The norm equation implies u≡±1 mod p, while P(−1)=±1 forces u≡1. Consequently v_p((u−1)/(2A))=v_p(L)+2v_p(v)≥0, contradicting the alleged denominator. Likewise a prime in the denominator of m/Q divides L and Q, and Q(1)=1 forces u≡−1, giving the same contradiction. Hence r/P and m/Q are integers. The former divides both v and r, so equals one. Now u−1=2A and L(m/Q)²=A+1. Because L>A and L=Bδ with B>A, this forces L=B=A+1, δ=1, and v=2. Finally Δ=1 gives 1+Bs=h=r² and 1+As=q=m². This proves the theorem.

**Independent finite control.** The remaining individually-square case must satisfy Bm²−(B−1)r²=1 and 1+Br² square. The verifier also enumerates the strictly larger necessary set before the Chebyshev argument. The known unit has second coordinate 2rm, and a qualifying fundamental v divides 2m since (v,r)=1. It is strictly smaller than 2rm. With K=2rm and V=Lm², the difference of squares

$$(Ku)^2−v²(2V−1)^2=K²−v²$$

implies 4vV≤K²−(v−1)², hence Lv≤r². For each coprime 1≤m<r, L is therefore uniquely determined by Lm²≡1 mod r² and 1≤L≤r². The verifier tests all permissible v|2m, all squarefree δ|L with δm²<r², and the fixed-square requirement (B−A)(1+Br²) square. No case survives for 2≤r≤6000. This numerical statement has a finite range. The theorem that the genuinely twisted sector is impossible holds without a bound on r.
