# Integral shifted roots on a D(1)-pair ladder

Let a<b be positive integers with N²=ab+1. Put g=gcd(a,b), A=a/g and B=b/g. Define (Pᵢ,Qᵢ) by the i-th signed power of [[N,a],[b,N]] on (1,1), uᵢ=(Pᵢ²−1)/a, wᵢ=N uᵢ+PᵢQᵢ and Cⱼ=(a+b+2(N+1)wⱼ)/g. For any j considered as a positive integral chart, the cubic product is (1+AX)(1+BX)(1+CⱼX). Charts with a smaller common divisor are covered by the same argument using that fixed divisor g in place of gcd(a,b), whenever A,B,Cⱼ are integral.

**Theorem.** Fix integers k≠0, d and ℓ≠0. Put j=ki+d. Each of the two candidate heights
```text
 X=((Pᵢ+Aℓ)²−1)/A,    X=((Qᵢ+Bℓ)²−1)/B
```
gives a positive integral square on only finitely many integer i. The conclusion holds for every rational shift δ≠0 in place of Aℓ or Bℓ whenever R^{2k−2}≠λ^{-4d−2}, with λ=N+√(ab) and R=(√b−√a)/(√b+√a). The latter condition holds for all such k,d if 2(a+b)/(b−a) is not integral.

The known inputs 666 on (1,8,28440881) and 145 on (5,24,3749) have exactly this shape on the Q leg, respectively with (j,i,ℓ)=(4,2,1) and (−2,−1,3). Both show up at a single known specialization. The theorem is ineffective and allows other exceptional indices.

## The square condition over the torus

Let z=λⁱ, L=(1+√(a/b))/2, l=(1−√(a/b))/2, and γ=√(b/a). Then P=Lz+l/z and Q=γ(Lz−l/z). Their respective two lifts above a given value are interchanged by z→R/z and z→−R/z, since l/L=R. Direct substitution in w gives
```text
 Cⱼ=K z^{2k}+C₀+J z^{-2k},
 K=2(N+1)L²λ^{2d+1}/(ag),
 J=2(N+1)l²λ^{-2d−1}/(ag).
```
Here C₀=−(A+B)/(N−1), J/K=R²λ^{-4d−2} and C₀+2√(KJ)=−2A/(N−1)<0.

Divide out the explicit square (P+δ)² or (Q+δ)². If the residual product is square in the complex rational function field, every simple zero of its first factor must be a zero of the second one. Such a zero has X=−1/D and hence Cⱼ=D, where D=B on the P leg and D=A on the Q leg. Apply this requirement to both lifts of a noncritical value. Equality of Cⱼ at z and ±R/z implies either J/K=R^{2k} or z^{4k}=R^{2k}. The second alternative forces |z|=√R.

Set s=√(1−A/B) and τ=√(B/A−1). The P targets are −δ±s. At least one is strictly outside [−s,s] and is a simple, noncritical level. The circle |z|=√R maps under P onto this real interval. On the Q leg the targets are −δ±iτ. They are simple noncritical levels, and the same circle maps to the imaginary axis. This excludes a square unless the exact symmetry J/K=R^{2k} holds. If k=1 it cannot hold. For other k it makes a nonzero power of R an algebraic unit and hence R a unit. This forces its rational trace R+1/R=2(a+b)/(b−a) to be integral.

## The symmetric case

Write z=√R exp(η+iθ) with η,θ real. In the symmetric case Cⱼ=C₀+2√(KJ) cosh(2k(η+iθ)). Since D>0>C₀+2√(KJ), every point above Cⱼ=D has η≠0, cos(2kθ)=1 and a single value of |η|. Therefore θ=πv/k for some integer v.

Now P=s cosh(η+iθ). Its only real levels on Cⱼ=D are ±s coshη. If the two targets −δ±s are noncritical, their difference 2s excludes their both being such levels, since coshη>1. A critical target requires δ=±2s. For an integer shift δ=Aℓ this would give A=1, |ℓ|=1 and B=4/3, impossible.

For Q=τ sinh(η+iθ), imaginary part ±τ requires cosh²η sin²θ=1. The nonzero real part −δ thus gives
```text
 K₁=δ²/τ²=q²/(1−q),    q=cos²θ ∈ (0,1).
```
All algebraic conjugates of q are nonnegative real, whereas the second root of q²+K₁q−K₁=0 is negative. As K₁ is rational, q is rational. Also 4q−2 is the sum of a root of unity and its inverse, so is an integer. Thus q=1/4,1/2 or 3/4 and δ²≤9τ²/4<B², impossible for δ=Bℓ. The final strict inequality follows from A≥1 and 4B²−9B+9>0.

## Integral indices

The residual product defines a connected geometric double cover of the z-line by the preceding nonsquare proof. It has a pole of even order 4+2|k| at each of 0 and infinity. Both base points split into two distinct geometric points on the smooth normalization. Over a fixed number field and outside a fixed finite set of places, z and z⁻¹ are integral because λ is a unit. The candidate coordinates on the cover are integral outside this same finite set at every required integer specialization, since the residual radicand lies in its ring of S-integers and a square root integral over that ring belongs to it. The finitely many zeros of P+δ or Q+δ may be considered separately. Siegel's theorem on S-integral points, applied to the normalization with these four points removed, proves finiteness.

The two original five-input coefficient triples are listed in [MathOverflow question 511399](https://mathoverflow.net/questions/511399). A statement of the S-integral point theorem with the points at infinity on the smooth model is in [Zannier, §1.2](https://doi.org/10.1007/s00209-022-03030-7).
