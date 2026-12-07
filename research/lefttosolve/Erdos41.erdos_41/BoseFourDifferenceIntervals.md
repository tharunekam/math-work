# Near-cubic intervals in the four-term differences of cubic-span B₃ rows

For every ε>0 there are arbitrarily large m-site B₃ sets A of nonnegative integers with diameter Oε(m³) and
```
[1,cε m^(3−ε)] ∩ Z ⊂ 2A−2A.
```
The signed sum permits shared or repeated sites. Any two genuinely new sites that extend A to a B₃ set must have difference outside this interval. Consequently every unthinned rounded affine graft of a donor containing consecutive integers requires slope larger than the interval length minus one, independent of translation. Exponent three is the largest possible for cubic span. There are also arbitrarily large m with a single absolute c>0, difference coverage [1,c m³], and diameter O(m³ log log m).

## Finite-field fibres

Let q be an odd prime power, θ a primitive element in the degree-three extension, and v=q³−1, R=q²+q+1. Write a(x)=log_θ(θ+x) modulo v for x in the ground field. The chart is modular B₃ because the difference of two monic cubics with the same value at θ has degree at most two and vanishes at θ. The residues a(x) modulo R plus the single additional mark 0 are Sidon: products of at most two linear factors agreeing up to a ground-field scalar agree as polynomials up to that scalar. Degrees distinguish the numbers of linear factors and monicity fixes the scalar. The infinity mark 0 represents 1.

For a nonscalar u in the extension, solve P(θ)=uQ(θ) for monic quadratics. The Q form an affine line of q distinct quadratics. Requiring the top coefficient of uQ to be one imposes one nonconstant affine linear equation on the two lower coefficients of Q: if u and uθ both lacked quadratic coefficients, u would be scalar. Both P and Q vary injectively along the line. Their discriminants E(w),F(w) are each either quadratic with square leading coefficient or nonconstant linear; when the slope of the coefficient of X vanishes, the constant coefficient varies. They cannot both be linear since both polynomial directions would be nonzero constants, forcing scalar u.

At least (q−5√q−16)/4 members have both discriminants nonzero squares. Sum (1+χ(E))(1+χ(F))/4 for the quadratic character and discard at most four zeros. Each of E,F,EF has character sum at least −(deg−1)√q unless scalar times a square. In the latter case the scalar is square: whenever an individual discriminant has even degree its leading coefficient is square, and whenever the product has even degree both factors must be quadratic. Its character sum is then nonnegative. The character estimate is the [standard Weil bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf).

Call u a singleton ratio if u=(θ+a)/(θ+b) for two distinct ground-field elements. Outside the singleton ratios the split P,Q cannot share a root by cancellation. Moreover each given root occurs in at most one P and at most one Q. Otherwise all P on the affine line would contain the same root −a. Then P=(X+a)(X+t) with t ranging over the ground field. Subtracting two identities shows u⁻¹(θ+a) has representative of degree at most one. As u⁻¹(θ+a)(θ+t) is monic quadratic, that representative must be θ+b, giving a singleton ratio. The same reasoning applies to Q by inversion.

## Exact integer lifts

Take c₀=1/1000 and q sufficiently large. Rotate the chart by an integer z modulo v so that at most 2c₀q+1 least nonnegative representatives lie in the top interval [(1−2c₀)v,v); such a rotation exists by averaging. Fix those upper sites and independently add either 0 or v with probability one half to each other site. The resulting primary row A₀ is still modular B₃, lies in [0,(2−2c₀)v), and has additional projective Sidon mark z modulo R.

For each d between 1 and c₀v with θ^d nonscalar and nonsingleton the field argument gives ≥q/8 witnesses on four distinct sites. Removing witnesses incident with one of the fixed sites costs at most two per site. Each remaining witness intersects at most four others, so greedy selection gives ≥q/50 pairwise disjoint witnesses for q large. The unlifted physical difference e lies in (−2v,2v) with e≡d modulo v. Hence (d−e)/v lies in {−2,−1,0,1,2}. At least one of the sixteen possible lift patterns attains d. Independence on disjoint witnesses and the union bound v(15/16)^(q/50)<1 give a single lift attaining every such d simultaneously.

For a singleton u there is a primary pair with physical signed difference e≡d modulo v. The width bound and d≤c₀v imply d−e∈{−v,0,v}. A single auxiliary edge of length v therefore repairs every singleton by using one primary and one auxiliary site on each side. In the zero correction case a common summand pads the difference.

## Scalar repair by a tower

Given a nonnegative B₃ row H normalized at zero, containing an edge q−1 and with [1,L]⊂2H−2H, put
```
A = A₀ ∪ (b+R H),       b≡z mod R,     6v<b≤6v+R.
```
Every all-primary triple sum is below 6v and every mixed or all-auxiliary triple sum exceeds 6v. For two triples each having at most two primary sites, reduce modulo R and subtract a common z from each side. This gives equality of sums of two marks in the projective Sidon chart, padding the primary factors with the mark z. Their primary multisets therefore agree; z is distinct from every primary residue and each primary residue determines its site. The remaining equal numbers of auxiliary summands agree by B₃ of H, padding with a common site when necessary. Thus A is B₃. Its auxiliary row contains the edge v and supplies all multiples R,2R,…,LR. Since only multiples of R have scalar u, its difference set contains the closed integer interval through min(floor(c₀ v),R(L+1)−1). The diameter of A is at most (7+diam(H)/(q−1))v. Translating to start at zero preserves the conclusions.

Start with H={0,Q−1} for a sufficiently large odd prime power Q. Use c=min(c₀,1/(2Q)); its initial required interval through c(Q−1) has no positive integer. Transfer successively at q_j=Q^(3^j), j=0,…,k. The identity v_j=q_(j+1)−1 supplies the next obligatory edge with no adjustment. The scalar multiples R_j k' up to cv_j require k'≤c(q_j−1), exactly the preceding band. The final set has between q_k and 2q_k sites, diameter at most (7(k+1)+1)v_k, and contains [1,cv_k] in its four-term differences. For fixed k and unbounded Q the coverage is of order q_k^(3−3^(−k)). Choose 3^(−k)≤ε. For fixed Q and growing k the covered fraction of v_k is fixed and k=O(log log q_k).

For the graft consequence, if a new pair has difference d=a+b−c−e with old summands then the equality after switching the new sites across it contradicts B₃ even when some old sites coincide. Consecutive donor integers after rounding have difference at most ceil(λ). The argument concerns an obstruction for prescribed seeds and donors, and leaves the existence of an unrestricted infinite cubic-density B₃ row open.
