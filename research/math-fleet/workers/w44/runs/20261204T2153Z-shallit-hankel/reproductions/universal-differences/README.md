# Repeated binomial factors as the entire finite Hankel predictor

Let a be the one-sided fixed word of 1→12, 2→23, 3→14, 4→32. Write E a_i=a_{i+1}. For all integers p,d≥1, all nonzero rational pairs (R,S) up to common scaling, and every k≥0, the sequence

$$
 (S E^p-R)^d a_{k+i},\qquad 0\le i\le dp
$$

has a nonzero entry. In particular, the coefficient vector of this polynomial, even after a monomial shift or zero padding, cannot be a Hankel nullvector of any allowable square order. This addresses arbitrarily many nonzero coefficients with arbitrarily large spacing. A general null polynomial can have other factors, and the original Hankel conjecture remains open.

## Eliminating all slopes except 1

Scale R,S to coprime integers. A zero entry among R,S gives a monomial, which is positive up to its scalar. If their signs differ, all terms of the operator have the same sign. Otherwise take R,S positive. A prime dividing R would divide every one of the dp+1 consecutive terms at the leading endpoint of the operator modulo this prime. A prime dividing S gives the same condition at the other endpoint. Each legal three-letter factor has gcd 1. When dp≥2, this forces R=S=1. When dp=1, the two equations would imply a three-letter factor x,y,z with xz=y²; none exists. Both three-letter facts follow by listing interiors and boundary-crossing factors in σ²(ij) for the nine adjacent pairs 12,14,21,22,23,31,32,41,42. The attached program does this exactly.

## A bounded-alphabet polynomial lemma

If a rational polynomial P of degree <d takes values in {1,2,3,4} at all integers from 0 to 2d−1, then:

* for d=2 its nonconstant vectors are (1,2,3,4) and its reverse;
* for d=3 its nonconstant vectors are (1,3,4,4,3,1) and (4,2,1,1,2,4);
* for d≥4 it is constant.

For the cases of degrees ≤3, enumerate at most 4⁴ initial values and use constant highest forward difference to extrapolate. In particular only constant cubics or lower remain bounded on the first eight points. The following exact norm inequality proves the rest simultaneously for unbounded degree.

Let P have exact degree s≥4, N≥2s+2 be the sample length, and set V=P−5/2. Its top difference h=ΔˢV is a nonzero integer. Among degree-s polynomials with top difference 1, the smallest squared Euclidean norm on 0,…,N−1 equals

$$
 C(N,s)=\frac{(s!)^2}{(2s)!}\binom{N+s}{2s+1}.
$$

Indeed, write G(x)=binom(x,s)binom(x−N,s) using polynomial binomial coefficients and let J=(s!)²/(2s)!·ΔˢG. The leading term of J is xˢ/s!. Shifting indices in the expanded difference shows that the inner product of ΔˢG with any B on the grid equals (−1)ˢ times the sum of G(j)∇ˢB(j) for j=s,…,N−1. The endpoint terms vanish because G vanishes at 0,…,s−1 and N,…,N+s−1. Thus J is orthogonal to all lower-degree polynomials. Substituting B=J and applying Vandermonde’s identity to binom(j,s)binom(N+s−1−j,s) gives ||J||²=C(N,s). Orthogonal projection gives ||V||²≥h²C(N,s).

For fixed s, C(N,s)/N is increasing in N since its nonconstant part is the product of N²−i², for i=1,…,s. Set A_s=C(2s+2,s)/(2s+2). Direct factorial simplification gives

$$
 A_{s+1}/A_s-1=
 (11s^4+39s^3+45s^2+25s+12)/
 [4(s+2)^2(2s+1)(2s+3)]>0.
$$

At s=4, A₄=143/50>9/4. This contradicts ||V||²≤9N/4 and proves the lemma.

## Proof for slope 1 on the specific word

Assume the displayed dp+1 consecutive outputs vanish. For each r with 0≤r<p, consider the progression a_{k+r+jp}. At least d consecutive d-th differences vanish, so its first 2d values agree with one rational polynomial of degree <d. For r=0 there are d+1 differences and 2d+1 values. These statements follow from Newton interpolation using the initial d entries.

For d=1 the equations are directly a length-(2p+1) word of period p, an overlap. For d≥4 every progression is constant by the polynomial lemma. Again the original word contains an overlap of period p. The fixed word is overlap-free by the attached companion all-squares proof, or by the independently checked overlap automaton.

For d=3 every six-term slice has equal middle entries at j=2,3. The slice r=0 is constant because none of the two exceptional six-term quadratics stays in 1..4 for seven terms. Hence the p-letter blocks starting at k+2p and k+3p agree, and their next letter at k+4p equals their first. This yields the forbidden overlap.

For d=2 and even p, a nonconstant four-term slice would place 1 and 4 at positions of the same parity. The substitution places 1 only at even positions and 4 only at odd positions. Thus all slices are constant, giving an overlap. For odd p, every constant slice uses only 2 or 3 since it meets both parities, while any nonconstant slice has its middle two terms in {2,3}. The contiguous length-2p interval from k+p to k+3p−1 consequently uses only 2 and 3. Such an interval has length at most 5, as is seen in the four eight-letter substitution blocks and their boundaries. Thus p=1. Its five-term progression must be constant, since neither four-term exception extends, yielding the final contradiction. ∎
