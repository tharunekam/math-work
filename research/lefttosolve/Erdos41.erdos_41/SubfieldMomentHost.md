# Density-one host transference at the quadratic subfield growth exponent

All conclusions of [SubfieldMomentResidues.md](SubfieldMomentResidues.md) hold simultaneously inside any prescribed host S⊆ℕ of asymptotic density one. One can also choose A globally inclusion-maximal among B_h subsets of the positive integers, avoid any finite forbidden set disjoint from the finite prescribed prefix F⊂S, and retain F as an initial segment. In particular there is such a maximal B₃ set inside S with A(X) ≫ X^{2/11}, its exact lower logarithmic exponent 2/11, positive prescribed sufficiently small critical upper density, and universal dominated joint spatial/profinite profiles.

## An invertible change of the moment digits

Use the notation of the companion notes. Write s=h−2, and write C,E∈F_p^s for the vectors of internal and external components of a²,…,a^{h−1}, respectively. Keep the two distinguished high digits i,j unchanged. Add an independent uniformly random affine function of (i,j) to every coordinate of C and to each of the two low components of a^h. Independently replace E with GE+λj, using uniform G∈GL_s(F_p) and uniform λ∈F_p^s. When s=0 this operation is omitted. The result is an invertible affine transformation of all field-coordinate digits. The high outputs by themselves still recover the original high sums when the number of new points is known. Recovering low sums when all h sites are fresh still recovers the original h-th moment. The count-marker proof is unchanged.

On the subfield j=0 the external digits are still zero. The position of the distinguished digit i gives x≤C_h p^h(i+1) as before, even after the low-digit randomization, since the whole low payload remains below L. For all j, sites lie in [jS₀,(j+1)S₀), where S₀=L b^{2h−3} is the cell width (the letter S continues to designate the host). The affine Vandermonde upper bound is preserved. For the profinite tests the leading low digit of a^h changes only by an affine polynomial in i for each fixed j. Its leading degree-h coefficient is still one, so the previous uniform discrepancy estimate continues to hold for every choice of these transformations.

Put H=ℕ∖S and ε_R=sup_{Y≥R}|H∩[0,Y]|/Y, tending to zero. Any fixed forbidden points can be included in H. R is the previous endpoint, comparable to p², and constants in the following bounds depend only on h. Restricting to integer Y, or adding a harmless 1 to its denominator, gives the same estimates.

## Surviving the thin subfield front

Fix i with j=0. Its low and internal digit coordinates are independent uniform field elements, hence its integer location is uniform on precisely p^{s+2}=p^h possible sites, all with the same distinguished i. These supports are disjoint for distinct i. Random affine functions at any two distinct inputs give independent outputs, so the locations for distinct i on this horizontal line are pairwise independent. For k≥p^{2/h}, let D_k count host misses among i=0,…,k−1. All locations are below C_h k p^h. Consequently

    E D_k ≤ |H∩[0,C_h k p^h]| / p^h ≤ C'_h ε_R k,
    Var D_k ≤ k.

For large R, Chebyshev bounds Pr[D_k>k/2] by O_h(1/k). Summing over the dyadic k from order p^{2/h} to p, including the endpoint p, gives o(1) failure probability. When h=2 the first and final k are both of order p; use k=p directly. Monotonic interpolation gives ≫k surviving subfield points among all initial k≥2p^{2/h}. For smaller k the old dense seed supplies the required p^{2/h} sites. Since the subfield points in question occur before height C_h k p^h, this preserves the first growth transition with constants uniform in the stage.

## Outer cells

For j≠0, fixed (i,j) gives uniform positions in a set of exactly p^{2s+2}=p^{2h−2} possible sites. The internal and low components are uniform and independent of the external components; GE+λj is itself uniform. Positions for different (i,j) come from disjoint supports, because i,j are physical digits. Let D'_t count the misses for all i and j=1,…,t with 1≤t≤p−1. These sites are all below (t+1)S₀, so E D'_t ≤ C_h ε_R p t.

When s>0, consider two distinct such inputs with j,j′ nonzero. If E(i,j)/j differs from E(i′,j′)/j′, their normalized output external vectors are a uniform ordered pair of distinct vectors in F_p^s. This follows from two-transitivity of the affine group. The joint law of all the digit coordinates is therefore bounded by p^s/(p^s−1) times the independent law; the internal and low coordinates are pairwise independent across distinct inputs and independent of the external vector process. In the remaining pairs the second moment coordinate gives the restriction

    2i+Bj = 2i′+Bj′,

where η²=A+Bη in the chosen quadratic basis. For fixed (i,j) this allows at most one i′ for each j′. Thus at most p t² ordered pairs need the trivial probability bound. For s=0 there are no external coordinates and all distinct input positions are pairwise independent. These observations give

    Var D'_t ≤ C_h [p t² + (pt)²/p]       (h≥3),
    Var D'_t ≤ pt                         (h=2).

For large R, Chebyshev bounds Pr[D'_t>pt/2] by O_h(1/p) uniformly in t. Summing over dyadic t and the endpoint p−1 costs O_h(log p/p). We can at the same time impose a total of o(p²) removed sites over the entire row, by Markov's inequality applied to its expected O_h(ε_R p²+p) misses. For example choose a relative loss threshold equal to the square root of the bound on the expected fraction. All these requirements hold together with positive probability for large p.

Select a transformation meeting the three requirements. Keep the surviving sites in the first J cells of the lower-growth skeleton from SubfieldMomentProfiles.md. The subfield and outer prefix bounds just proved give the same lower estimates up to constants until this skeleton is exhausted; at its completed height it still supplies ≫pJ sites. If J=1 use the completed subfield, and if J is bounded use the first outer cell or the subfield. At all later heights the skeleton alone supplies the required X^γ. At macroscopic scales the number of deleted sites is o(p²), so the prescribed spatial/profinite approximations and upper-profile stages survive even if every deleted point belonged to a requested bin. The dense terminal reserve loses only o(p²) points. Its last occupied cell has j comparable to p, guaranteeing the necessary endpoint size, and on the full-profile stages the last occupied cell has j/p→1. Every upper bound is preserved by deletion.

## Global maximality and forbidden points

Use the two-point gadget of [MaximalDensityOneProjectiveExtension.md](MaximalDensityOneProjectiveExtension.md) after each block. Enumerate the positive integers. If the next y is absent and still admissible, choose d in [K E,2K E] so y+d and y+2d both belong to S outside the finite forbidden set, where E is the stage endpoint and K>2h+2 is fixed. The density-one property excludes o(E) choices of d, as both affine maps are injective; y≤E for all sufficiently late stages. The requirement d>h(E+y+1) can be ensured by enlarging K. Adjoining the two sites preserves B_h: reducing an h-sum equality to its constant part and its coefficient of d first recovers the old multiset and the number of new sites by B_h of the old row with y, then the coefficient of d fixes both new multiplicities. Adding y later would allow y+(y+2d)=2(y+d). For early stages simply choose d sufficiently large. Already inadmissible y needs no gadget.

Only two new sites at a height comparable to E occur before the next quadratic block. Hence the preceding count remains comparable to the next old endpoint to power 1/h, the normalized upper ratio changes by o(1) on these extensions, and the all-height X^γ lower bound persists between E and this next endpoint. Later points are larger than every preceding endpoint. The finite forbidden set was excluded in every choice, and every absent positive integer is eventually permanently blocked. This establishes global maximality as well as all the quantitative and profile conclusions.

The independent projective-host construction and exact pairwise-uniform affine-line sampling appear in [ProjectiveChartHostSampling.md](ProjectiveChartHostSampling.md). The separate front-preserving transformations above are needed for the stronger uniform power at the smaller quadratic-field endpoint.
