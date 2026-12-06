# Two curves contain every completion of a sparse moment-curve coset

Let G={(a,a²,a³): a∈F_q}, in characteristic greater than three. Let H≤F_q* have index m=o(q^{1/8}), and choose any one coset S of H. Every B₃ set containing γ(S), for sufficiently large q, is contained in

    G ∪ {(0,0,v):v∈F_q}.

Thus even one coset, whose fraction of the curve can tend to zero, restricts possible completions to at most 2q−1 ambient points. The same assertion holds for any parameter set containing such a coset. The [vertical criterion](VerticalMomentCosetCriterion.md) determines exactly when vertical sites can actually be adjoined together.

**Uniform counting statement.** If w lies outside these two curves, fix any five ordered cosets for a,e,f,b,c. For all but O(1) positive a in the first coset, there are q/m⁴+O(√q) ordered, five-distinct-site solutions to

    w+γ(b)+γ(c)=γ(a)+γ(e)+γ(f)

with e,f,b,c in the other four cosets. All implied constants are absolute. No class-product compatibility condition is needed. In contrast, on the vertical axis the intrinsic positive parameters satisfy an exact multiplicative relation.

## The fixed-a curve and its four coordinate functions

Write h=w₁ and let u=(h²−w₂)/2 and v=(h³−3h w₂+2w₃)/6 be its formal elementary symmetric coordinates. Equal power sums in the displayed five-site equation give

    a+e+f = h+b+c,
    ae+af+ef = u+h(b+c)+bc,
    aef = v+u(b+c)+hbc.

For generic fixed a, take the smooth projective curve X_a parametrizing the ordered two positive mates e,f and the ordered two negatives b,c. Projection to e makes X_a the degree-two cover of the projective e-line from the [pair-discriminant calculation](MomentCurveQuarterDeletion.md): f is rational in e, while b,c are the roots of their specified quadratic. After translating coordinates by h, the discriminant has four simple roots for all but O(1) a. Thus X_a is geometrically connected and has genus one. Projection to b likewise has degree two from the mixed formula, with the other negative c rational in b. All coordinate functions have bounded degree, uniformly across q and w.

At e=0, the three elementary equalities give

    (ha+u−h²)f = −(u−h²)a−(h³−2hu+v).

The coefficient of f is identically zero in a exactly when h=u=0, the vertical axis. Assuming this exclusion, the displayed mate is finite generically. It is identically zero exactly when u=h² and v=h³. Here h≠0, and Newton's formulas give w=(h,−h²,h³)=−γ(−h). Off the auxiliary locus −G it is nonzero generically. Since the positive column discriminant is not identically zero in any fixed e-column (including e=0 after translation), the fibre e=0 is unramified for generic a and provides a simple zero of e. Its b,c are finite by the first two elementary equalities.

Moreover b,c are both nonzero generically on e=0. Simultaneous positive and negative zero would give a representation w=γ(a)+γ(f)−γ(c) or the same statement with b,c exchanged. Such a signed two-positive, one-negative representation of an outsider has a unique unordered positive pair and a unique negative site: equate two expressions, cross-multiply by adding both negative sites to the opposite sides, and use the full three-moment uniqueness over the algebraic closure. A cancellation within either signed expression would put w on G. Hence at most O(1) choices of a give this overlap. By symmetry, f also has a simple zero with the other three coordinates finite and nonzero.

At b=0, the mixed formula gives a generically finite negative mate c. Explicitly, after translation by h the formula is T_{a−h}(−h)+h with the Möbius function from [the coset obstruction](MomentCurveCosetObstruction.md); its denominator is a monic quadratic in a−h. The negative mate cannot vanish identically, since with b=c=0 the three positive moments equal the fixed outsider w and determine at most one positive multiset. Finite b,c imply finite e,f from the first two elementary equalities. The same signed representation argument excludes e=0 or f=0 for generic a.

The only remaining issue is whether the mixed b=0 fibre has a simple zero. In translated coordinates the outsider is (0,2U,−3V), where U=−u and V=−hu−v. The original column b=0 is the translated column b' =−h. The mixed quartic can vanish identically along it only if (b')²+4U=0 and V+Ub'=0, as the pair-discriminant proof shows. These equalities say u=h²/4, v=0, i.e. w=(h,h²/2,h³/4)=2γ(h/2). Off this locus the b=0 fibre is unramified for generic a, providing a simple zero of b. By the symmetry exchanging b,c the analogous statement holds for c.

## Independence, including the two exceptional zero fibres

At either infinite fibre we have a simple pole of the corresponding coordinate for generic a. The positive-pair and mixed quartics both have nonzero leading coefficient (a−h)² in the second parameter after translation. A degree-four squarefree discriminant with nonzero leading coefficient has an unramified fibre at infinity. The mates there are generically finite and nonzero:

* At b=∞ one has c=h+T_{a−h}(∞)=a−U/(a−h). This is nonzero for generic a.
* At e=∞ one has f=(ha+u−h²)/(a−h). This follows by taking the leading e-terms in aef=h(ae+af+ef)+(u−h²)(a+e+f)+(h³−2hu+v). It is generically nonzero unless h=u=0, the excluded vertical axis.

Suppose e^i f^j b^k c^l is an mth power on the geometric X_a. If w∉−G, the separate simple zeros of e and f established above give m|i,j. This step remains valid on 2·G because the positive-pair column there is unramified. The simple pole of b at which c is finite and nonzero then gives m|k, irrespective of any e- or f-poles there. The analogous c-pole gives m|l.

If w∈−G, its nonzero point cannot belong to 2·G in characteristic greater than three: −γ(d)=2γ(t) would force t=−d/2 and 3d²=0. Thus the separate simple zeros of b,c give m|k,l first. The simple pole of e at which f is finite nonzero gives m|i, and exchanging e,f gives m|j. This exhausts all nonvertical outsiders and establishes geometric Kummer independence of the four functions even when a particular zero fibre is ramified.

The simultaneous mth-root cover of all four functions, with any nonzero constant coset twists, therefore has degree m⁴ and is geometrically connected. Each function is a projection of degree at most two, so its zero and pole supports have absolute bounded size. Riemann–Hurwitz gives genus O(m⁴), since this cover is tame. Above a compatible rational point away from the poles and branch points there are exactly m⁴ rational solutions of the coset-root equations. Hasse–Weil gives the claimed q/m⁴+O(√q) count.

O(1) exceptional points of a generic X_a suffice to discard repetitions. Repeated positives remove a bounded set (f is a nonidentity Möbius involution generically), and equality b=c is a discriminant root. A shared positive and negative site reduces to the uniquely determined signed triple for w. If the fixed a is the common site, the remaining sites are determined up to their order. Otherwise, a is one of the at most two positive entries of that signed triple and may be excluded among the exceptional values of a. As soon as m=o(q^{1/8}), every assigned class pattern has a genuine witness. Putting all five classes equal proves the completion statement.

The [finite regression](moment_coset_completion_loci.js) constructs 8,506,512 actual ordered simple witnesses from the symmetric-coordinate equations on 32 field/index/outsider choices. All class patterns appear in all 32 cases, including w∈−G and w∈2·G. The [receipt](receipts/moment-coset-completion-loci.json) contains the separate counts.
