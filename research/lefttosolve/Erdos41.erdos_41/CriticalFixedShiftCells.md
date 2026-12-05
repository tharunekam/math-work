# Simultaneous near-maximal shared collisions at fixed integer shifts

For every integer K≥1 and ε>0 there are finite integer B₃ sets split into three equal colors of size m→∞ with largest color diameter D≤C(K,ε)m³, such that for every nonzero integer t with |t|≤K,

    t ∉ A−A,     B(t)/m² ≥ 3/2−ε.

Here B(t) counts the colored triple-sum translates that share a vertex. The following construction actually gives B(t)/m²=3(H+1−|t|)/(2(H+1)) simultaneously, for any fixed H≥K. Take H sufficiently large depending on K,ε. Thus the fixed-shift, positive-cubic-density regime permits an arbitrarily close approach to the universal 3/2 bound on every shift in an arbitrary finite interval, with the cubic density constant allowed to depend on that interval and accuracy. This does not impose a fixed uniform positive density as H and K grow.

## A linearly large collection of equal-step quadratic-residue progressions

Fix H and let W be any van der Waerden number for two colors and progression length H+1. Color the nonzero elements of a large prime field Fₚ by square versus nonsquare. At least p(p−1)−W(p−1) ordered W-term progressions in Fₚ avoid zero. Every one contains a monochromatic (H+1)-term subprogression by van der Waerden's theorem applied to its ordered positions. No given ordered subprogression is selected from more than W² original progressions: the start index and index stride determine the larger progression uniquely when p>W. There are therefore ≫ₕp² monochromatic ordered progressions. Multiplication by one fixed nonsquare exchanges monochromatic square and nonsquare progressions bijectively. Thus ≫ₕp² ordered progressions consist entirely of nonzero squares. Averaging over their nonzero steps gives one step d with ≫ₕp starts.

Normalize the progression parameters by d⁻¹. There are now ≫ₕp starts a for which d(a+j) is a nonzero square for every 0≤j≤H. Greedily choose starts whose normalized intervals are pairwise separated by more than K modulo p. Each selection excludes at most 2(H+K)+1 other starts, which is independent of p. Discard O(H) starts, if necessary, so that the chosen representatives a,a+1,…,a+H do not wrap from p−1 to zero. Keep 3M such intervals with M≫ₕ,ₖp. The van der Waerden step d may depend on p; the final integer shifts in the statement are fixed ordinary integers.

## Antipodal cells and exact integer lifts

Use the rescaled cubic moment curve

    T(x)=(x²/(2d), x, x³) ∈ Fₚ³.

This is an invertible linear change of the ordinary three moment coordinates; equality of its triple sums identifies the underlying parameter triples by Newton's identities for p>3. For each cell s=a+j choose one of the two roots x of x²=ds; the cell uses both x and −x. Their sum of T-vectors is (s,0,0). Distinct cells have disjoint field vertices because the normalized square values s are distinct and nonzero.

For each chain use a fixed color pair, assigning its two field vertices at every cell one to each color. Use M chains of each type 12,13,23, so every color has m=2(H+1)M vertices. Give the first cell vertex its integral coordinatewise representative u in [0,p−1]³. Give the opposite vertex the integral vector (a+j,0,0)−u; it reduces to the correct T(−x). Add (2p,2p,2p) to every vertex and use radix 16p+16 to encode the coordinates as a single positive integer, with the s coordinate least significant. All digits lie between 0 and 4p. Equality of integer triple sums implies equality of their coordinates modulo p, since triple sums do not carry. Thus the ordinary integer set is B₃. Its total span is O(p³), and m≫ₕ,ₖp proves the cubic diameter bound.

For each 1≤t≤K, an integer single difference t would force equal middle coordinates modulo p, hence equal field parameters. Indeed, adding t to the least significant digit cannot carry when p is sufficiently large. Therefore t is outside A−A. The same applies to the negative shifts.

Any two pair sums differing by t have the same field sum of their underlying parameters (middle coordinate S) and the same sum of cubes, but their sum of squares differs by 2dt≠0. The latter implies distinct parameter products. The formula x³+y³=S³−3Sxy then forces S=0. Each pair must therefore be an antipodal pair of one cell. Distinct chosen cells have distinct normalized square parameters, and the separation of their chains excludes records between different chains. The exact integer difference between the pair sums of cells a+j and a+j+t is t, by construction. There are exactly 3M(H+1−t) positive oriented colored-pair records; sign reversal gives the same formula with |t|. Each record has m distinct shared-vertex triple lifts, and the common vertex is unique since t is not a single difference. Dividing by m² gives the asserted simultaneous formula.

The companion verify_fixed_shift_cubic_cells.mjs selects square-residue chains in explicit prime fields, builds the integer points, exhausts all unordered triple sums, and checks the exact translated colored-triple counts at every tested fixed displacement.
