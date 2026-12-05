# Positive marks, rational 2-torsion, and the Vieta recurrence

Let F(X)=(1+aX)(1+bX)(1+cX) for distinct positive integers a,b,c, and let E be the elliptic curve Y²=F(X) with identity at infinity. These results give necessary conditions on the marked positive integer inputs in MO 511399.

## Different positive inputs give different classes after 2-torsion and sign

Take any ordering i,j,l of a,b,c, with T=(−1/i,0). For positive integers u,v set

    H = j+l+(u+v)jl+i(uvjl−1).

Every term is nonnegative and j+l>0. Translation by T would require jl(1+iu)(1+iv)=(i−j)(i−l). Subtracting the right side from the left gives iH>0. This applies to u=v as well.

For a direct check with the group law, a chord through T and through signed points at u and v would have equal slopes from T. Squaring and clearing denominators gives

    F(u)(1+iv)²−F(v)(1+iu)²=(u−v)(1+iu)(1+iv)H.

For u≠v the right side is nonzero. At a repeated input, a tangent through T would instead require F′(u)(1+iu)=2iF(u). The difference is (1+iu)H(u,u)>0. Consequently the conclusion includes all signs and tangent cases, and positive integral points cannot have order four. Torsion.lean proves the identities and all three inequalities with integer arithmetic.

## Primitive Vieta triples

In the notation of the first checkpoint Δ=(a+b+c)²−4(ab+bc+ca). For every primitive positive a≤b≤c and integer k satisfying Δ=kabc, Descent.lean proves that (a,b,c) is obtained by permutation and Vieta mutations from (1,1,k+4). It also proves that the three values equal Aᵢ,Aⱼ,Aₗ in the recurrence defined in Recurrence.lean. One index is the sum of the other two, and their common divisors divide one. Together with additivity this implies pairwise coprimality. This is a necessity statement, so it permits the harmless index zero when a slope value is zero.

On sorted distinct triples write c′=kab+2a+2b−c. We have 0<c′<b and cc′=(a−b)². At P=(0,1), the abscissa of P+(−1/c,0) is (c−a−b)/(ab). If it is an integer n, then ab(n−k)=a+b−c′. For a≥2 this is strictly between zero and ab. For a=1 it is positive and at most b, forcing n=k+1 and c′=1. This gives b=k+4 and c=(k+3)². The translates by −1/a and −1/b give negative abscissae, so all integral positive translates of P are covered. Translate.lean checks the integer classification.

When k>0 the tangent at P gives x(2P)=k/4 and y(2P)=−1−(a+b+c)k/8. The secant through P and 2P has slope −8/k−(a+b+c)/2. The cubic group law gives

    x(3P)=8(k(a+b+c)+8)/(k²abc).

In the coprime-index representation, A₁=1, A₂=k+4 and A₃=(k+3)². The sequence is strictly increasing. Distinct positive slopes have a≥1, b≥k+4 and c≥(k+3)². For k≥2 this gives x(3P)≤24/25. For k=1 the initial triple (1,5,16) gives x(3P)=3. Each other distinct triple has b≥16 and c≥45 and hence x(3P)≤7/9. Third.lean proves that the only positive integral n satisfying the displayed rational formula is n=3 on (1,5,16).

## Bounds for the global rational torsion census

Let r≥s≥t>0 be the reciprocals of a≤b≤c. Put g(z)=(z+r)(z+s)(z+t) and e₁=r+s+t, e₂=rs+rt+st, e₃=rst. Write D=e₂²−4e₁e₃. The abscissae are unaffected by the quadratic twist needed to make the cubic monic. The tangent formula is 4g(x)z=g′(x)²−4g(x)(e₁+2x) when z=x(2P).

For u=x+r,v=x+s,w=x+t, we have (uv+uw+vw)²≥3uvw(u+v+w) by summing three squares. Thus 4z≥x−e₁ when g(x)>0. If Q has order three then x(2Q)=x(Q), and its abscissa z obeys

    3z⁴+4e₁z³+6e₂z²+12e₃z=D.

We have D≤(rs)². Indeed (rs)²−D=t[2rs(r+s)−t(r−s)²], whose bracket equals (s−t)(r−s)²+s[(r−s)(r+s)+4rs]. Thus a nonnegative order-three abscissa has z²<rs. For a point of order four above the root −t, (z+t)²=(r−t)(s−t), giving rs−z²=t(r+s+2z)>0 for z≥0. The same argument with a permuted root uses that the product of the other two roots' absolute values is at most rs.

When b≥100 and x≥1, change to dimensionless r′=r/x≤1, s′=s/x≤1/100 and t′=t/x≤1/100. The value z/x is

    [1−2e₂′−8e₃′+(e₂′)²−4e₁′e₃′]/[4(1+r′)(1+s′)(1+t′)].

The denominator is at most 8.1608, and the numerator is at least 0.958592, using e₂′≤0.0201, e₃′≤0.0001, e₁′≤1.02. Hence z/x>0.11. TorsionBounds.lean formalizes these rational inequalities and polynomial identities. The finite enumeration and the application of Mazur's rational torsion theorem are separate work by the W122 collaborators.

## Reproduction

Run Lean 4.33.1 from this directory.

```sh
export LEAN_PATH=.
lean -o Vieta.olean Vieta.lean
lean -o Recurrence.olean Recurrence.lean
lean -o Descent.olean Descent.lean
lean Translate.lean
lean Third.lean
lean Torsion.lean
lean TorsionBounds.lean
```
