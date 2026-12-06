# Nine polynomial binary-point orbits for every rational shape

Take λ=u/v>1 rational in lowest positive terms, Δ=u²−v² and T=vS for the shape in ThreeParameterTwistedFamily.md. Put D=T²−Δ and C=D/v². This paper classifies all polynomials X in Q[T] for which (1+X)(1+CX) is a square in Q(T), then gives a finite exact specialization of the classification at every eligible integral neighboring chart.

Let Y²=(1+X)(1+CX), H=2DX+D+v² and V=2vY. Then H²−DV²=(D−v²)²=(T²−u²)² and Y is a polynomial by integrally closedness. Over the Laurent coordinate z=T+√D the conjugation is z↦Δ/z. Set a=u−v, b=u+v. For i,k∈{0,1,2}, let e be the least nonnegative residue of i+k mod 2 and set

$$E_{ik}(z)=(z-a)^i(z-b)^{2-i}(z+a)^k(z+b)^{2-k}.$$

All polynomial solutions arise from the nine orbits

$$H+\sqrt D\,V=(z²/Δ)^m\,\frac{(-1)^i a^{2-i-k}}{4Δ^{(4-i-k+e)/2}}z^e E_{ik}(z),\qquad m\in\mathbb Z.$$

Indeed above T=±u the conjugate root pairs are a,b and −a,−b, while the Laurent ring Q[z,z⁻¹] is a unique factorization domain. The norm identity forces exactly the displayed multiplicities. Write r=√Δ. At z=r we have H=v² and V√D=0; the same holds at −r. Using (r−b)=−(r/a)(r−a) and r+b=(r/a)(r+a) yields Eᵢₖ(r)=4(−1)ⁱa²v²(r/a)⁴⁻ⁱ⁻ᵏ. This both forces the parity of the remaining unit exponent and determines its rational scalar, including when r itself is rational. Conversely these normalized Laurent elements and their conjugates give polynomials H,V. Their norm is the claimed polynomial by its divisor and its value at r. Both roots of D give H=v², so X=(H−D−v²)/(2D) is polynomial and supplies the converse.

Now suppose T comes from a pair of integral adjacent inputs in the rational shape, with primitive integer C>1. The parity recurrence makes T an integer and the fixed-shape condition M=(u²−v²)/gcd(u−v,2)² divides h+1. There is always a prime p|Δ with d=vₚ(Δ)−2vₚ(2T)>0. If an odd prime p divides Δ, then h≡−1 modulo p and the recurrence gives P′ⱼ≡(−1)ʲ[(u−v)+2uj] modulo p, where P′ⱼ=vPⱼ. Hence T=(P′ⱼ+P′ⱼ₊₁)/2≡±u≠0 modulo p. If Δ is a power of two, u,v are odd and 8|Δ. The two consecutive P′ terms are even and their sum is always 2 modulo four, by the recurrence starting at (u−v,(4h+1)(u−v)−2v). Thus T is odd and p=2 works.

The two p-adic roots of z²−2Tz+Δ have distinct integer valuations vₚ(2T) and vₚ(Δ)−vₚ(2T), by the two length-one segments of its Newton polygon. Therefore the two valuations of z²/Δ are ±d. Write L for the reduced positive denominator of the rational prefactor of zᵉEᵢₖ in the formula. The m=0 word is integral at both primes after multiplying by L; its two valuations sum to 2vₚ(T²−u²). For integral X giving a square binary value, rational Y must be integral, so H and V are integers. Consequently

$$|m|\le\left\lfloor\frac{2v_p(T²-u²)+v_p(L)}{d}\right\rfloor.$$

The verifier takes the minimum over all usable primes and checks every integer index in the resulting interval, with both conjugate signs covered by the nine orbits. The group of all specialized binary solutions can be larger than the specializations of these polynomial identities.

The positive search uses two domains. For the 1,293 curves in the integer-λ census, it checks 354,347 words and obtains 25,984 distinct positive integer binary inputs counted per model. For every rational λ and every positive coefficient or Pell height admitted by the off-diagonal fixed-index criterion at |j|≤50, the complete enumeration checks 6,178,118 (j,u,v) choices and obtains 199 distinct four-mark models. Their nine-orbit enumeration checks 38,561 words and obtains 2,561 positive integer binary inputs. The full cubic checks recovered Dujella's 666 and three existing inputs on (1,8,161). The rational shapes 7/3 at h=9, 9/4 at h=64 and 47/21 at h=441 are previously studied Fibonacci specializations of B=4(h+1).
