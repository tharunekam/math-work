# A six-input obstruction for every fixed Gold restriction of the form q+h

Let j≥2 and k≥1 be fixed, h=2^j(2^k+1)−1 and q=2^m. On GF(q²), the differential uniformity of x↦x^(q+h) is at least six for every sufficiently large odd m. The smallest offset is h=11, already covered for every odd m≥5 in the complete degree46-nondyadic packet (ed726072cc4a09fdb6500f749ba96b189d9a26f6). For every other h in this family put r=(h−1)/2 and δ=4r(r−1). The explicit sufficient condition is q≥δ^4.

## A nonexceptional polynomial over the binary field

Write P_i(T) for the polynomial satisfying P_i(X²+X)=X^i+(X+1)^i. Thus P₀=0, P₁=1, P_i=P_(i−1)+T P_(i−2). For odd r≥7 put f_r(T)=T P_r(T)². P_r is monic of degree (r−1)/2, has constant 1, and has simple roots: they correspond to the pairs λ,λ⁻¹ among nontrivial rth roots of unity, via T=λ/(1+λ)². Therefore f_r has degree r, its derivative is P_r², every finite ramified point has index two, their common value is zero, and the sole unramified point above zero is zero.

Suppose f_r exceptional over F₂. Decompose it into polynomials indecomposable over F₂. Each factor is exceptional, since a composition that permutes infinitely many finite extensions has both factors bijective on the same extensions. The classification of indecomposable exceptional polynomials of degree coprime to the characteristic gives, up to affine changes over F₂, odd-prime-degree monomials or Dickson polynomials D_p(T,a). See Michael Zieve, “Exceptional polynomials,” Handbook of Finite Fields, §8.4, especially results 8.4.9 and 8.4.11. A monomial factor is impossible: at some finite point of the entire composite its odd ramification index p divides the local index. Every remaining factor is an affine translate of D_p(T,1), since the only nonzero binary scalar is one. For odd p, D_p has finite branch value zero and exactly one unramified preimage there, at zero; this also follows directly from T=u+u⁻¹, D_p(T,1)=u^p+u^(−p).

The branch value of the outermost nonlinear factor must be zero. Every finite branch value of the inner composite must map to zero, and must be the unique unramified point in that outer fibre: otherwise ramification indices multiply to at least four. Thus the branch values and the unramified centres of all adjacent Dickson factors align, recursively. Their translations cancel internally. The composition identity D_a(D_b(T,1),1)=D_ab(T,1) now gives f_r=D_r(T,1), because f_r has target branch value zero and unramified source centre zero.

Set r=2n+1. The Dickson identity D_r(T,1)=T^r P_r(T⁻²) follows on putting the two roots of Z²+Z=T⁻² equal to u/T,u⁻¹/T. Consequently f_r=D_r(T,1) would make P_r reciprocal. The recurrence for P gives [T^i]P_r=binom(r−1−i,i) modulo two. Lucas's theorem makes this coefficient one precisely when the binary AND of i and 2(n−i) vanishes. Its reflected coefficient is one precisely when the binary AND of n−i and 2i vanishes. For each n≥3 one may take i from the following list indexed by n modulo 16:

    1,3,5,1,1,2,2,1,1,3,4,1,1,2,2,1.

These i lie in [0,n] at every relevant n. The two tests differ by inspection of the lowest four bits (both i and 2i are below sixteen), so P_r is not reciprocal. This contradiction proves f_r nonexceptional. For r=1,3,5 the reciprocal test instead holds. The argument treats every odd r≥7, whether r is prime or composite.

## Three pairs in a common fibre

By the geometric criterion for exceptionality of separable polynomials, the off-diagonal curve (f_r(T₁)+f_r(T₂))/(T₁+T₂)=0 has an absolutely irreducible component C defined over F₂. It dominates the y-line with y=f_r(T₁)=f_r(T₂). At infinity the degree-r polynomial map f_r has odd tame total ramification. In the geometric normal closure a local parameter may be chosen as y^(−1/r), and the r roots have distinct leading coefficients in μ_r. At any place there above infinity, T₁,T₂ have simple poles with distinct leading coefficients; y has pole order r. This implies that for λ∈F_(2^k) and ε₁,ε₂∈F₂, every nontrivial sum

    λ(y+1)+ε₁(T₁+1)+ε₂(T₂+1)

has an odd pole: order r if λ≠0, order one otherwise. None can be an Artin–Schreier difference. These assertions remain valid for the subfield of the ordered pair, since a difference there would remain a difference after extension to the geometric normal closure.

Over C adjoin U_i²+U_i=T_i+1 (i=1,2) and Z^(2^k)+Z=y+1. Over algebraically closed constants these give degree 2^(k+2); the additive-extension characters for the last equation are precisely the Artin–Schreier classes λ(y+1), as seen by the trace polynomial on λZ. Independence was shown by pole orders. This geometric degree is also the upper bound on the arithmetic degree obtained by adjoining the three indicated roots. The resulting curve is therefore geometrically integral over F₂.

In its affine five-coordinate model the equations have degrees at most r−1,2,2,r, since r≥2^k. Bézout bounds component degree by δ=4r(r−1) and its normalization has genus at most (δ−1)(δ−2)/2 by plane projection. The hyperplanes at infinity and T₁=T₂ remove at most 2δ places. Hasse–Weil consequently supplies a remaining F_q-rational point for q≥δ^4.

For odd m choose w∈GF(q²) with w²+w=1, so w^q=w+1. Put x_i=U_i+w for i=1,2. Then x_i²+x_i=T_i and x_i^q=x_i+1, giving the common derivative output

    x_i^(q+h)+(x_i+1)^(q+h)=T_i P_(h−1)(T_i)=T_i P_r(T_i)²=y.

In the ground field take x₀=Z^(2^(−j)), denoting the inverse of the jth binary Frobenius. On the subfield the power is x^(h+1). Its derivative is (x^(2^k)+x+1)^(2^j), which equals y at x₀. Each x_i gives its companion x_i+1. The two trace-one pairs are disjoint since T₁≠T₂, and the ground-field pair has relative trace zero. This gives the six claimed inputs in the actual quadratic field.
