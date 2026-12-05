# Fixed positive coefficients: two further trace-chart criteria

Let q=2^m. In a quadratic field the two actual ground-field input pairs and one relative-trace-one pair construction gives concrete additional unbounded cases of differential uniformity at least six for x^(u q+v).

## Odd coefficients with dyadic gap

Take odd 1<u<v and v−u=2^L. Write u+v=2^j b, b odd. If b=1 the base restriction gives q inputs at output one. Otherwise, whenever b is neither Gold nor Kasami, the power has a six-input derivative fibre in every sufficiently large half-degree, of either parity. If b is Gold or Kasami, the same conclusion holds at all sufficiently large half-degrees with gcd(u,q−1)>1.

On a relative-trace-one pair x,x+1 put T=x²+x. Its derivative output is exactly T^u, since P_(2^L)=1. The full normal closure of T^u=y with all the quadratic lifts U²+U=T+η has branch only at 0 and ∞. At zero it has only tame ramification; all the AS equations are étale there. At infinity the tame u-extension makes every T a scalar multiple of y^(1/u); all nontrivial AS characters have a simple pole there. Its largest positive upper break over the y-line is 1/u<1.

The ground-field normal closure of H_b(Z)=y is unramified at zero. Thus the two full geometric normal closures can have no common nontrivial extension: a shared cover would have just the possible branch infinity with upper break strictly below one, impossible by the Riemann–Hurwitz estimate proved in EVEN-OFFSET-BRANCH-SEPARATION.md. If b is neither Gold nor Kasami, the Hernando–McGuire absolute-factor theorem supplies a geometrically integral F₂-component of the actual ground-pair curve. Its degree is at most b−3. Join it to one trace sheet T^u=y and its quadratic lift; the result is geometrically integral over GF(q). A five-input-coordinate or eliminated four-coordinate model and the plane projection/Hasse–Weil argument give rational points off infinity and both ground translation diagonals for every sufficiently large q. Explicitly the component degree is at most 2(b−3)max(u,b−1). Its three pairs follow by taking inverse output Frob^(j) on the ground inputs and the usual relative-trace-one quadratic lift on the trace sheet.

Alternatively if λ∈μ_u(GF(q)) is nonidentity, two distinct trace tags T and λT already have identical output. Their two AS lifts are geometrically independent on the rational T-line by the distinct leading coefficients at its pole. Join them to one independent H_b(Z)=y sheet by the same normal-closure disjointness. The degree bounds are uniform in λ and η, so this works for all sufficiently large q with gcd(u,q−1)>1, even when b is exceptional APN.

Combining this with TWO-ODD-COEFFICIENTS.md, the only remaining cases in this positive odd-coefficient regime which can recur have dyadic gap, exceptional-APN b and gcd(u,q−1)=1. The u=1 case has already been completely excluded asymptotically in ALL-ODD-OFFSETS.md.

## Opposite-parity coefficients whose finite branch values separate

Take positive odd u and positive even v. Assume b=u+v is neither Gold nor Kasami. In particular a, the odd part of b−1, is greater than one. If the nonzero finite branch sets of the two folded maps H_b and F are disjoint, then x^(u q+v) has six inputs in a derivative fibre for all sufficiently large m. Here F(T) is defined by

    F(X²+X) = X^v(X+1)^u + X^u(X+1)^v.

Assume F is separable. Adding AS(T+η) over a single trace tag introduces no finite branch. The ground cover H_b has no branch at zero, and its largest upper break at infinity is 1/a<1. The global disjointness proof and the two-ground-pair construction therefore apply exactly as above. This is a finite algebraic criterion in the fixed coefficients.

In particular the criterion always holds whenever |v−u+1| is a strictly positive power of two. Indeed differentiating the displayed identity gives

    F'(X²+X) = X^v(X+1)^(u−1) + X^(u−1)(X+1)^v.

Since the two remaining exponents differ by a power of two, this equals (X²+X)^min(v,u−1). Thus F is separable, and all possible finite ramification occurs over the input T=0. There F(0)=0 because both exponents are positive. The root F(T)=y is geometrically connected as a polynomial map. This proves an additional infinite mixed-parity family, with the same trace-twist argument valid at both parities of m.

The exceptional-APN hypothesis in the sufficient criteria refers to the fixed ground exponent b; it follows from Hernando–McGuire, arXiv:0903.2016, whose normalized pair-curve formulation is detailed in EVEN-OFFSET-BRANCH-SEPARATION.md.
