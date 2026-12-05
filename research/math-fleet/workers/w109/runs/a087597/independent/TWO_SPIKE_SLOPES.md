# Confinement of two variable decimal spikes

Let T(n)=n(n+1)/2 and D be the ordinary decimal adjacent-absolute-difference map. Let I be a fixed compact subinterval of (1,∞). Consider the solutions in nonnegative integers to

    D(T(n)) = T(2S),    S = 10^r + 10^s,    s/r ∈ I,    r>0.

**Proposition.** All exponent pairs (r,s) of these solutions lie in a finite union of rational affine lines. In particular there is no solution sequence with r→∞ and s/r converging to a finite irrational number greater than one.

This is a paper argument using the p-adic Subspace Theorem and the triangular-input growth estimate in W53's fixed-output proof. It gives neither an effective list of the lines nor finiteness on every rational affine line. The exponents r and s vary independently at the outset.

## The digit equation and the size of the variables

Discard s=2r, an affine line already accounted for. Put x=10^r, y=10^s, m=T(n), L equal to the number of digits of m, z=10^L and t=3(2n+1). The output word has the five nonzero digits of

    2x² + 4xy + 2y² + x + y.

Their positions r, s, 2r, r+s and 2s are distinct. They can be adjacent without any decimal carries. Fix the leading input digit a in {1,…,9}, the terminal digit u in {0,…,9} and the five signed transitions. There are finitely many choices. The standard telescoping formula on consecutive input digits gives

    t² = B(x,y) + 8az,
    B(x,y) = b₀ + 80(ε₁x + ε₂y + 2ε₃x² + 4ε₄xy + 2ε₅y²),
    b₀ = 9−8u,     εᵢ ∈ {−1,1}.

The highest output digit is 2 at position 2s, so L≥2s+2. W53's Ridout argument shows that for every sufficiently large triangular m, D(m)>m^(1/4). Since D(m)≤10^(2s+1), we also have L=O(s)=O_I(r). In particular r,s,L are comparable and |t|≤10^(Cr) for a constant depending only on I. Bounded r contributes finitely many exponent pairs.

## Exponential monomials and rational linear relations

Here is the Subspace Theorem argument, including the version needed after restricting the variables. We use the absolute values at ∞,2,5. Since b₀≡1 modulo 8, choose a square root ρ of b₀ in the 2-adic numbers. This is an algebraic coefficient. The ratio E=(B(x,y)−b₀+8az)/b₀ has 2-adic valuation at least r−O(1). Fix one of the two signs of the square root. For fixed N, the first N terms of ±ρ(1+E)^(1/2) give a polynomial W_N(x,y,z) with a nonzero constant term and

    |t−W_N(x,y,z)|₂ ≤ C_N 2^(−Nr).

Indeed v₂(binomial(1/2,i))≥−2i, so the tail has valuation ≥N(r−O(1)) for large r. Form the vector consisting of t and the values of the distinct monomials occurring in W_N, including 1. It is a primitive integer vector. Use the coordinate forms at ∞ and 5. At 2 replace the t-coordinate form by t−W_N and retain the other coordinate forms. The forms are independent at each place, and all monomial coordinates are {2,5}-units. By the product formula the product of the absolute values of the forms is at most

    |t|∞ |t|₅ |t−W_N|₂ ≤ C_N 10^(Cr) 2^(−Nr).

Choose N large enough to make this exponentially decreasing. With N fixed the vector height is ≤10^(C' r) for some C'. Schlickewei's Subspace Theorem puts the vectors in finitely many proper rational linear subspaces.

Each subspace supplies a nonzero rational relation. If the t coefficient vanishes we get a nonzero polynomial relation J(x,y,z)=0 since the monomials were distinct. Otherwise t is a rational polynomial in x,y,z and squaring gives another nonzero polynomial relation: B(x,y)+8az cannot be a polynomial square since it has odd degree one in z.

Whenever a fixed nonzero Laurent polynomial vanishes at powers of ten, at least two of its exponent weights must differ by only boundedly much. In fact compare the absolute value of the largest-weight term with the sum of the others. The gap between the two largest weights is at most log₁₀((number of other terms)·max|coefficient|/min|coefficient|), and ties are allowed. The exponent weights are integer linear forms. Their bounded integer differences take finitely many values. Applied to J, this confines every sufficiently large solution to one of finitely many integer affine planes in (r,s,L). A plane independent of L already gives the required line in (r,s).

## Second application on an affine plane

Write the remaining plane as cL=αr+βs+d with integers c>0, α, β, d. Fix r₀,s₀ in {0,…,c−1} in the respective residue classes, and let L₀=(αr₀+βs₀+d)/c, which is integral in a realized class. Set U=10^((r−r₀)/c), V=10^((s−s₀)/c). On this class

    x=10^r₀ U^c,    y=10^s₀ V^c,    z=10^L₀ U^α V^β.

Negative α, β and L₀ are permitted. Substitute into the same binomial approximation and combine equal Laurent monomials before applying the Subspace Theorem again. The valuation error and height estimates are unchanged up to constants. Each surviving nonconstant monomial was a nonnegative monomial in x,y,z multiplied by a fixed power of ten; hence its value is an integer for all sufficiently large observed solutions. No nonconstant monomial in the original expansion can become a constant on a plane supporting infinitely many solutions, since r,s,L all tend to infinity. The constant coordinate is 1. Thus the same primitive-vector argument applies.

If the resulting rational relation omits t, it is a nonzero Laurent relation in U,V. If it contains t, it gives a rational Laurent polynomial representation for t. Squaring now either gives a nonzero Laurent relation or a Laurent square identity on the entire plane of parameters. Every nonzero Laurent relation confines (r,s) to finitely many affine lines by the same largest-weight argument. It remains to exclude the Laurent identity when the plane contains an unbounded set of observed solutions.

## Excluding a Laurent square identity

Rescale U,V by the positive real algebraic constants 10^(r₀/c), 10^(s₀/c). In the new variables Z,W the hypothesized identity has the form

    F(Z,W)² = B(Z^c,W^c) + γ Z^α W^β,    γ=8a·10^(d/c)>0.

Here F is Laurent over a real number field. In particular the five packet coefficients in B are precisely the integers displayed above. The rescaling of the free head term introduces no coefficient adjustment in the lower-degree arguments.

There exist positive integers i<j with j/i≠2 and H=αi+βj≥2cj, as follows. A sequence of solutions with r→∞ on the plane has a subsequence with s/r→θ∈I. Since L≥2s+2, α+(β−2c)θ≥0. If the inequality is strict, choose a nearby rational j/i. If the expression vanishes at θ and is not identically zero, choose a nearby rational value on the strict side. This is possible since θ>1, and formal specialization need not stay inside the original interval. Otherwise α=0 and β=2c. In that case H=2cj for every slope and the plane itself requires L=2s+d/c with d/c an integer ≥2. Hence γ≥800.

Specialize Z=T^i, W=T^j. The result is a Laurent square in one variable. Its right-hand side is a polynomial with nonzero constant b₀. Therefore its square root is an ordinary polynomial by the valuation at T=0. Put D₀=2cj, the largest degree of a packet. If H>D₀ the leading coefficient is γ. In the only case where equality H=D₀ was used, γ≥800, whereas the packet coefficient at D₀ has absolute value 160; cancellation of the leading term is impossible. Thus the degree is H and H must be even, say H=2h.

The constant root coefficient p₀ is real and satisfies p₀²=9−8u. This forces p₀∈{±1,±3}. Write the other root coefficients as p₁,…,p_h. Up through degree h the packet coefficients alone occur and all are multiples of 5. Comparing coefficients inductively through

    2p₀ p_k = B_k − ∑_{t=1}^{k−1} p_t p_(k−t)

shows that each p_k is a rational number in 5ℤ_(5). The leading head has degree 2h, so it never enters this recurrence. At every degree strictly between h and 2h the square coefficient is therefore divisible by 25 in ℤ_(5). But the packet at D₀ has coefficient ±160 and the packet at E=c(i+j) has coefficient ±320. Both have 5-adic valuation one. The choice j/i≠2 prevents any collision of packet degrees.

* If h=D₀/2, then h<E<2h, a contradiction at E.
* If D₀/2<h<D₀, then h<D₀<2h, a contradiction at D₀.
* If h≥D₀, then the coefficients at degrees h+1,…,2h−1 all vanish. Descending from 2h−1 shows p_(h−1)=…=p₁=0 because p_h≠0. The square has no coefficient at E, although 0<E<D₀≤h. This is the last contradiction.

Every plane has therefore either finitely many pairs or finitely many projected lines containing its exponent pairs. Taking the finite union proves the proposition. Along any one unbounded rational affine line in a compact positive ratio interval, s/r tends to a rational value. This proves the asserted irrational-slope exclusion.

## Dependencies and limitations

This argument extends W53's one-variable output analysis to two independently chosen spike exponents. It applies the classical arithmetic approximation theorems as paper results; this is not a Lean kernel receipt. Fixed rational affine lines with nonzero intercept can produce coefficients multiplied by different powers of ten after a one-variable reparametrization, so the five-adic unit test does not automatically eliminate those lines. Ratios tending to 1 or infinity are outside the uniform compact-interval statement above. A087597 remains open.

- [W53's growth estimate and fixed-output Subspace Theorem argument](https://github.com/tharunekam/math-work/blob/e707a3b88ac51052a0e0d687261167b80a5f4feb/research/math-fleet/workers/w53/runs/20261204T2236Z-a087597/inversion/DECIMAL_INVERSE_RIGIDITY.md)
- [J.-H. Evertse, The p-adic Subspace Theorem, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)
