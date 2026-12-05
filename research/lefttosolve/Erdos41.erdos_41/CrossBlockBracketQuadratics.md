# Bracket quadratics on rich B₃ blocks and the global triple sumset

Let

    P(n)=g n² + ∑_(j=1)^s a_j n floor(b_j n),
    c=2g+∑ a_j b_j,

with fixed real coefficients. This includes the basic nonclassical phase n↦e(a n floor(bn)). Define the compact rotation subgroup H as the closure in T^(1+2s) of the integer orbit with frequency vector (c,a_1,…,a_s,b_1,…,b_s), let V be the tangent subspace of its identity component, and define the real functional

    L(v)=v_c+∑(b_j v_(a_j)−a_j v_(b_j)).

There are two cases. If L is nonzero on V, then for rich integer B₃ blocks B,C of growing unrelated lengths, arbitrary |u_b|,|v_c|≤1, and arbitrary integer translations h,

    E_(x∈B,y∈C) u_x v_y e(P(x+y+h)) → 0

uniformly in the weights and h. In particular this holds for n↦e(a n floor(bn)) whenever 1,a,b are rationally independent. If L vanishes on V, the phase itself is a bounded piecewise continuous function of finitely many linear rotations and a periodic coordinate. Thus this case reduces to the linear rotation factor. Coefficients of P are fixed in this theorem. The coefficient-varying physical-scale inverse theorem for ordinary polynomial phases is in [CrossBlockWeylInverse.md](CrossBlockWeylInverse.md).

## A finite-carry frequency and exact integer triple sums

Define

    θ(n)=c n+∑(b_j {a_j n}−a_j {b_j n})          mod 1.

The defect θ(m+n)−θ(m)−θ(n) lies in a fixed finite set, since each fractional part has a zero-or-one carry. The distribution of θ(n) for 0≤n≤M tends to the image of Haar measure on H by the indicated piecewise affine functional. This follows from equidistribution on a compact rotation subgroup. The lifted cube [0,1)^(1+2s) cuts each affine component of H into finitely many polytopal pieces; a coordinate constant on a component introduces no internal discontinuity there. If L is nonzero on V, every piece of full Haar dimension pushes forward to a nonatomic measure. The limiting circle law is therefore nonatomic, and the greatest proportion of integers mapping into an arc of radius ε_M→0 tends to zero uniformly in the arc's center. Translation of the integer interval preserves this assertion because θ has finite additive defect.

The same conclusion holds for any rich B₃ block B⊂[0,M]. If K selected vertices are in an ε-arc under θ, at least K(K+1)(K+2)/6 **different** ordinary triple sums are in [0,3M] and have θ-values in a bounded finite union of 3ε-arcs, by the finite defect. Since |B|³≥η³ M, an arc containing a positive proportion of B would contradict the preceding integer limit. The argument for a simple linear rotation implies that each irrational b_j-coordinate of the individual vertices is uniformly nonconcentrated in shrinking arcs as well. Rational coordinates have a fixed finite range.

## The pair phase

Write the two integers as x,y and first omit h. Expand each floor of b_j(x+y) into the two separate floors plus its zero-or-one carry. After collecting all separate endpoint factors and fixing the carries, the crossed phase is

    2gxy + ∑[a_j x floor(b_j y)+a_j y floor(b_j x)].

Modulo one, replace a_j y by {a_j y} in its product with the integer floor. Replacing floor(b_j x) there by b_j x−{b_j x} gives

    x θ(y) − ∑ {a_j y}{b_j x}               mod 1.

The last exponential is a bounded superposition of separated endpoint weights, uniformly in x and y: expand exp(−2πi u v) as its uniformly absolutely convergent power series on [0,1]², then multiply the finitely many expansions. For a translation h, the expansion of P(x+y+h) has the same crossed phase. All terms involving h are endpoint phases after fixing the finitely many carries, with their boundary positions simply translated.

To justify fixing the carries, partition the individual fractional parts {b_j x} and {b_j y} into a fixed grid, keeping the rational ones exact. A carry is constant on each of the paired cells except when a fractional sum lies within O(grid width) of one of finitely many thresholds. On fixing one endpoint the chance of that event is bounded by the concentration in a short arc of the other endpoint. The previous integer argument makes the total boundary error arbitrarily small uniformly for large blocks, even as h changes. Each regular grid-cell restriction separates the endpoints. With the longer block taken as the variable x (the original crossed phase is symmetric), apply the local sixth-moment estimate of [CrossBlockBilinearWeyl.md](CrossBlockBilinearWeyl.md) to S(θ(y)) with arbitrary bounded weights on x. The sample arc occupancy at radius 1/N is o(|C|) as just proved; cubic lower occupancy on the longer block absorbs the factor N. Thus all the separated correlations vanish. First fixing a grid and a power-series approximation and then improving them proves the displayed cancellation.

## Algebra of the exceptional case

Choose 1,ξ₁,…,ξ_m rationally independent spanning 1,c,all a_j,all b_j over Q. Write their coordinate vectors as c=(c₀,c'), a_j=(A_(j,0),A'_j), b_j=(B_(j,0),B'_j), with all entries rational. The condition L|V=0 means for each i≥1

    c_i + ∑(b_j A_(j,i)−a_j B_(j,i))=0.

Comparing coefficients of 1 and ξ_k gives c_i=∑(A_(j,0) B_(j,i)−B_(j,0) A_(j,i)) and ∑(A_(j,i)B_(j,k)−B_(j,i)A_(j,k))=0 for i,k≥1. This also proves the advertised sufficient condition for a single bracket: the nonrational coordinate vectors for a,b have nonzero exterior product if 1,a,b are rationally independent.

Here are details that the exceptional phase is an observable on a rotation. Take D clearing all denominators and make the integer row vectors A_j^*=D A_j and B_j^*=D B_j. Decompose

    (n,nξ₁,…,nξ_m)/D = l+z

into its integer and fractional vectors. With C=∑ (A_j^*)^t B_j^*, the bracket sum ∑ a_j n floor(b_j n) is congruent modulo one to z^t C l plus a fixed piecewise polynomial of z. Indeed the omitted term is ∑(A_j^*·z)floor(B_j^*·z), apart from integers. Write C=S+K into symmetric and skew-symmetric parts. The symmetric product is

    z^t S l = ((l+z)^t S(l+z)−l^tSl−z^tSz)/2.

The first term before division is ∑a_jb_j n², the second depends modulo the required bounded denominator only on l in fixed residue classes, and the third is a bounded function of z. The exceptional-case identities give K_(i,k)=0 for i,k≥1 and 2K_(0,i)/D²=c_i. Consequently the skew term is a sum of K_(0,i)(z₀l_i−z_i l₀). Each parenthesis equals

    z₀ ξ_i n/D − ξ_i n²/D² + l_i n/D.

Its first part is a linear rotation depending on the finite state n mod D, and its last part contributes only bounded residue information after multiplication by the half-integer K_(0,i). The surviving total quadratic coefficient is

    g+(∑a_jb_j)/2−∑K_(0,i)ξ_i/D²=c₀/2,

which is rational. Its exponential is periodic. All l_i residues can be read off from finer fixed linear rotations {nξ_i/(D D')} for an appropriate integer D', and l₀ residues from n mod DD'. This proves the piecewise rotation description. For the example a=b=sqrt(2) and g=0 the leading quadratic coefficient is rational and the bracket does indeed reduce to a rotation observable.

## Consequence for the actual infinite set 3A

If an infinite positive-integer B₃ set A had positive lower cubic density, its **global** sumset 3A={a+b+c:a,b,c∈A} would have positive lower ordinary density. Indeed the triple sums of A∩[0,N/3] are distinct up to permutation and all lie below N. For every nonexceptional phase above,

    (1/N) ∑_(0≤t≤N) 1_(3A)(t) e(P(t)) → 0.

Every representation of t≤N uses vertices ≤N. Use the full ordered triple average of vertices in A∩[0,N], restricting a+b+c≤N. The true indicator gives each unordered triple once; terms with vertex repetitions number O(N^(2/3)), so division of the ordered count by six changes the normalized sum by o(1). Fix the third coordinate as h; the pair bound is uniform. A sharp t/N window can be approximated by a continuous cutoff and then by separated exponential factors, since conditional on two coordinates a boundary interval of length εN contains at most O(1+(εN)^(1/3)) choices of the third. The same proof works for finite signed-triple label clouds, where the negative vertex is required to differ from the two positive ones as in CrossBlockFourTermWeyl. By positive ambient density and injectivity, multiplication by any fixed bounded Haar-Riemann-integrable observable of finitely many linear rotations is allowed for the global 3A statement: approximate it in Haar L¹ along the full integer orbit by trigonometric polynomials, and bound the error on 3A by the full interval error.

The inverse result for the specified finite bracket-polynomial class is a direct expansion; it is not a classification of all nilmanifolds or all generalized polynomial expressions. No conclusion of true repeated integer triple sums follows here. The unrestricted root remains open.
