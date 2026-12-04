# Characteristic-zero incidence constraints on a CM unit palette

Suppose the normalized sites include 0,1, all nonzero differences are units in C=Q(ζ_M), all doubled edge directions belong to μ_M, and the original real plane sites have no three collinear. For a prime-power component p^a of M put m=M/p^a and K₀=Q(ζ_(p^a)). Either all sites lie in K₀ and n≤p, or n≤3(m−1). The second bound holds without a restriction on residue characteristic. In particular when the odd conductor is 3·5^a, take M=6·5^a and p=5 to obtain n≤15. This counts sites, independently of the number of distances. In combination with the large-characteristic slope lemma it gives a full global conclusion for M=6p^a for every prime p>3.

## A complex line arrangement from prime-power directions

Color each edge by its doubled direction modulo μ_(p^a). If two incident edges have the same color, the triangle in question has all three edges of that same color, by the integral triangle lemma in [the CM proof](cm_unit_directions.md). Normalize one of those edges to endpoints 0 and 1 by dividing by its difference. Both doubled directions from its third site to 0 and 1 then lie in μ_(p^a), and they are distinct by the original no-three-collinear assumption. The two-anchor formula shows that its normalized third coordinate belongs to K₀.

Now view the original complex numbers as vectors in C over the field K₀. Thus at any pin all neighbors with a given quotient color belong to a single affine K₀-line through the pin. There are at most m determined lines at each pin. If the entire set is on a K₀-line, its inclusion of 0 and 1 puts it in K₀. Reduction to F_p, using ζ_(p^a)↦1 and the unit differences, gives n≤p. Otherwise any determined K₀-line contains at most m points: a site outside it joins all its points on different K₀-lines.

Project the finite K₀-configuration to a K₀-plane, preserving all distinct sites and all noncollinear triples in this vector-space geometry. One may take a generic pair of K₀-linear functionals on its finite-dimensional span. For each noncollinear triple the nonvanishing of the projected affine determinant is a nonzero polynomial condition (one can send the two independent differences to a basis). Each distinct pair likewise imposes a nonzero polynomial condition. Their finite product cannot vanish everywhere over the infinite field. Collinear triples are automatically preserved by linearity. The resulting K₀-valued plane embeds in the complex projective plane and has the same point-line incidences.

Suppose n>3(m−1) in the noncollinear branch. Here m≥2; for m=1 one pin would have at most one line and all sites would be on it. Every line has at most m≤2n/3 sites. By duality [Langer, Proposition 11.3.1, equation (11.3.1.1)](https://arxiv.org/pdf/math/0012180#page=35) gives at least n²/3+n incidences of sites with their determined complex lines. Its sole multiplicity hypothesis for that inequality is absence of a line containing more than 2n/3 sites. Our projection has at most m incidences per site, so n²/3+n≤mn, contradicting n>3(m−1).

## Direct check for the exceptional small characteristic 5

The weaker n≤16 in Q(ζ_(3·5^a)) also follows from Hirzebruch's earlier inequality and illustrates how the incidence structure is faithfully recovered in characteristic five. Reduce modulo a prime over 5 in the field C. The residue is F₂₅: ζ_(5^a) maps to one, and a primitive cube root maps to a root of the irreducible polynomial X²+X+1 in characteristic five. Complex conjugation reduces to the fifth-power map since 5≡−1 modulo three. All site residues are distinct.

For three sites first normalize two to 0 and 1, preserving the unit and direction conditions. Their residues are F₅-collinear in F₂₅ exactly when the normalized third residue lies in F₅. In that case its doubled directions to the two endpoints both reduce to one. These directions are roots whose prime-to-five parts reduce injectively, so both lie in μ_(5^a). The original normalized third site is in K₀ by the two-anchor formula. Conversely an integral normalized third site in K₀ reduces to F₅. Thus the collinear triples, and hence every line determined by two or more sites, agree in the finite affine plane AG(2,5) and the lifted complex projective plane. This field C has dimension two over K₀ directly.

If n≥17, the lifted set is noncollinear since no finite line has more than five points. Let tⱼ count the 30 finite affine lines containing j sites, including j=0,1. Their incidence moments are Σj tⱼ=6n and Σ binom(j,2)tⱼ=binom(n,2). In the dual complex arrangement the same tⱼ for j≥2 count intersection multiplicities. There are no n-fold or (n−1)-fold intersections. Consequently [Hirzebruch, Arrangements of Lines and Algebraic Surfaces, §3.1, inequality (3)](https://hirzebruch.mpim-bonn.mpg.de/id/eprint/244/1/hirzebrucharr.pdf#page=20) gives t₂+t₃≥n+t₅. The two incidence moments give

    4(t₂+t₃−t₅)=n(19−n)−3t₁+t₅+t₃≤n(19−n)+30.

For n≥17 this upper bound is strictly less than 4n. This contradiction gives n≤16. Langer's bound above improves it to 15.

The point-line incidence counts in these arguments refer to the auxiliary plane over K₀. Its collinearity differs from collinearity in the original real plane.
