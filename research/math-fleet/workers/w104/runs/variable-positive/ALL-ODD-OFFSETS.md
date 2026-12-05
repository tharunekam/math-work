# Six derivative inputs for every fixed positive odd offset q+h

For every fixed positive odd h there is a bound M(h) such that, for every m≥M(h) and q=2^m, the differential uniformity of x↦x^(q+h) over GF(q²) is at least six. The result applies to both parities of m, and does not require the power to be a permutation. It rules out the complete fixed-offset family asymptotically in A401119. The bound may depend on h.

## The two trace-one pairs

Let h>1 and write h−1=2^(e+1)r with r odd and e≥0. Write h+1=2^j b with b odd; when b>1 write b−1=2^L a with a odd. Let P_i(X²+X)=X^i+(X+1)^i. In a quadratic extension, a relative-trace-one input x satisfies x^q=x+1 and gives derivative output

    x^(q+h)+(x+1)^(q+h) = T P_(h−1)(T) = T P_r(T)^s = f(T),
    T=x²+x,  s=2^(e+1).

The polynomial f is monic of odd degree D=1+2^e(r−1). For r>1 its only finite branch value is zero. P_r is separable with nonzero roots, as proved using μ_r in GOLD-RESTRICTION-OBSTRUCTION.md (a45a177cc8dbba77af58b89d7c311fbaa37e45b2). At any root of P_r the local index is s: the factor T is a unit and P_r has a simple zero. Its local different exponent is also s, since f'=P_r^s. The unique unramified preimage of zero is T=0.

For e=0 and r≥7 the earlier paper proves f nonexceptional over F₂: the odd-degree exceptional classification would give f=D_r(T,1); reciprocity of P_r contradicts its explicitly certified binomial coefficients. For e>0 and r>1, nonexceptionality follows directly from the different. Otherwise an indecomposable exceptional outer factor, up to binary affine changes, is either an odd-prime-degree monomial or D_p(T,1). A monomial ramification index cannot divide any finite index of f. Choose a finite double point in an outer Dickson factor. Its different exponent is at least two. Above this point every inner local degree must equal s/2, an even integer because s≥4. The inner local different exponent is at least s/2, by wild ramification. The different in the composite is at least s/2+(s/2)·2=3s/2, contradicting the exact different s. The argument includes the case of a single indecomposable factor, because its putative inner local degree would have to be s/2 rather than one.

Nonexceptionality supplies a geometrically integral off-diagonal component of f(T₁)=f(T₂) defined over F₂. Its degree is at most D−1, as the polynomial quotient by T₁+T₂ has that degree. For each finite ground field K=GF(q) choose η∈K of absolute trace one. Over that component adjoin the two equations U_i²+U_i=T_i+η. At a place above infinity in the geometric normal closure of f(T)=y, put θ^D=y. The full splitting there is tame and the roots expand as T_i=ζ_i θ+O(1) with pairwise distinct ζ_i∈μ_D. Thus T₁+η, T₂+η and their sum each have a simple pole. The two quadratic lifts are geometrically independent, so their curve is geometrically integral over K. Translation of η changes no geometric ramification.

## The ground-field pair and geometric disjointness

Assume b>1. Let H_b(Z)=(Z+1)^b+Z^b. Over algebraically closed constants consider the intersection of the two normal closures over the y-line:

1. The full splitting field of f(T)=y, together with the Artin–Schreier lifts U²+U=T+η for every one of its roots.
2. The splitting field of H_b(Z)=y.

The first can ramify only at zero and infinity. All the added Artin–Schreier equations are étale at each finite place because the monic polynomial f makes all tags integral there. The second is unramified at zero: its b−1 roots are the distinct elements 1/(1+λ) for λ∈μ_b other than one. Thus their common normal subcover can ramify only at infinity.

In the tame local coordinate θ of the first cover every binary sum of Artin–Schreier right sides has either one simple pole, if its linear leading coefficient is nonzero, or is regular. Over algebraically closed residue all regular terms are Artin–Schreier differences by Hensel's lemma. This accounts for all conjugate trace tags, including combinations whose leading terms cancel.

For the second cover use the exact local normal form from INTEGER-FULL-FIBRES.md (a79f7e3dd05fcc4c33e04ace9fa4f7887dde2f71). After tame adjoining ξ^a=y, all its wild characters are represented by λξ. Every nonzero such class has a simple pole. This description follows by a Laurent coordinate change H_b(Z)=(V^(2^L)+V+c)^a and the trace pairing for the resulting additive equations; over algebraically closed constants the constant c can be absorbed.

One always has D>a in the cases at hand. For e=0, j≥2 and D=2^(j−1)b−1>b−1≥a. For e>0, j=1 and a=r, while D−r=(2^e−1)(r−1)>0. After the common tame pullback of degree lcm(D,a), the two nonzero character spaces have distinct odd pole orders lcm(D,a)/D and lcm(D,a)/a. Every sum with nonzero members from both has odd leading pole order and cannot be an Artin–Schreier difference. Their elementary wild extensions are therefore disjoint after the tame pullback. In particular the common normal subcover before pullback has no wild ramification at infinity. A nontrivial geometric cover of the projective line cannot be tame only at infinity: Riemann–Hurwitz in degree d>1 would give 2g−2≤−2d+(d−1)<−2. The geometric Galois intersection is trivial. This step does not require the two local tame degrees to be coprime.

The polynomial H_b(Z)−y therefore stays irreducible after adjoining the chosen pair and its two Artin–Schreier lifts over algebraically closed constants, since H_b(Z)−y is the connected polynomial map of degree b−1 and its full splitting field is geometrically disjoint from the first normal closure. The resulting K-curve is geometrically integral.

## Uniform field bound and actual inputs

Put δ=4(D−1)max(D,b−1). The model in the five affine variables T₁,T₂,U₁,U₂,Z has four equations of degrees at most D−1,2,2,max(D,b−1). Bézout and plane projection give degree at most δ and normalization genus at most (δ−1)(δ−2)/2. At most 2δ places lie over infinity or T₁=T₂. Thus q≥δ^4 suffices by Hasse–Weil. The choice of η can vary with K; all coefficients then lie in K and the bounds are uniform.

Choose w∈GF(q²) satisfying w²+w=η, so w^q=w+1. For a good K-point take x_i=U_i+w (i=1,2) and take x₀ as the unique element of K with x₀^(2^j)=Z. The first two pairs give the common derivative y by the trace-one identity. On K the exponent is h+1=2^j b, so the last pair has derivative H_b(Z)=y. The first two pairs have different T_i and relative trace one, while the ground-field pair has relative trace zero. Together with their translates by one these are six distinct inputs.

## Small and dyadic cases

- For h=1 the map is the relative norm, with derivative x+x^q+1, each fibre on its image having q inputs. Whenever b=1, including h=3 and h=7, the ground-field restriction is a Frobenius power and gives q inputs at output one.
- For the exceptional folded case e=0,r=5, i.e. h=11, the complete q+11 packet ed726072cc4a09fdb6500f749ba96b189d9a26f6 gives at least six for every odd m≥5. For even m use f=D₅(T,1). Let λ be a primitive fifth root and α=λ+λ⁻¹∈F₄. The conic T₁²+T₂²+αT₁T₂+α²=0 is smooth and geometrically irreducible, and is defined over every such K. It is parametrized by T₁=u+u⁻¹, T₂=λu+λ⁻¹u⁻¹; hence D₅(T₁,1)=D₅(T₂,1), generically off the diagonal. The same geometric disjointness and arbitrary η trace lifts apply with D=5, b=3, a=1. The model degree bound improves to 2·2·2·5=40, so q≥40^4 suffices for the six-input conclusion. Independently, the even-m exponent q+11 is divisible by three and never a permutation.
- The remaining r=1 offsets have h=1+2^k, k≥1. For fixed k and m>2k, cyclic Frobenius rotation by 2m−k places the lone bit at zero and gives exponent 1+(q+1)2^(m−k) modulo q²−1. In ANTIPODAL-CUBICS.md at W104 commit c335b01ae4649bf739001967f7f379413d90ab7c, runs/quadratic-census, the proof excludes uniformity at most four for m≥4 and all indices other than zero and m/2 (with m−1 treated by the subfield fibre). Here m−k lies strictly between m/2 and m. The Bracken–Leander alignment m=2k is a single finite possibility for a fixed k. This supplies the actual fibre lower bound for all sufficiently large degrees in each dyadic case.

Taken together these cases prove the assertion for every fixed positive odd h. The ambient exponents can still vary with m in many other ways; this theorem is an obstruction in one fixed-offset regime of A401119.
