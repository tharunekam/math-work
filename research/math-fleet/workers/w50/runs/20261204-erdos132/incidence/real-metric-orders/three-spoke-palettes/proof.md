# Three common spoke levels above a three-site internal child

Consider a subparent with at most four children, each of size at most three. All squared distances within a child lie in {1,3}. The three squared distances between children lie strictly between 0 and 3, are distinct, and exclude 1. Suppose the subparent has more than three times its number of sites in interchild edges. Choose a three-site child. The side squares of that triangle, up to relabeling, are (1,1,1), (1,1,3), or (3,3,1); an all-long triangle is excluded by the separate diameter argument.

**Conclusion.** The three increasing squared distances are either (1/4,3/4,7/4) or ((2−√3)/2,1/2,(2+√3)/2). In the second case the chosen internal triangle is short equilateral. This proof uses only three actual anchor coordinates, elementary integer-polynomial calculations, and six outsider sites. It is independent of the planar nine-site classification; the classification gives a separate check.

## Six outsiders and an internal pair

If there are s outsiders, the three anchor spokes contribute 3s edges, so more than nine outsider–outsider edges cross child boundaries. Two outside children of size at most three allow at most nine such edges. Hence all three outside children are occupied. The total size is at least nine because a four-part graph on n≤8 vertices has at most 3n²/8≤3n edges. Choose six outsiders meeting all three outside children. Their sizes are (3,2,1) or (2,2,2). Select a pair i,j from the same child, and write its squared separation as a∈{1,3}. Distinct outsider sites have distinct anchor-label profiles by three-point trilateration.

## Elimination in the gap ratio

Write the three squared levels as ℓ, ℓ+B, ℓ+Bt with B>0 and t>1. Place the three anchors at 0,e₁,e₂. Put r=|e₁|², s=|e₂|², g=r+s−|e₁−e₂|² and Δ=4rs−g²>0. For each of the 27 choices (h₀,h₁,h₂)∈{0,1,t}³ let u=h₀−h₁ and v=h₀−h₂. Subtracting the first squared spoke length from the other two fixes the outsider's scalar products with the anchors. Substitution in its norm gives

    Δℓ = N₀ + B Lᵢ + B² Qᵢ,
    N₀ = rs(r+s−g),
    Lᵢ = (2rs−gs)uᵢ + (2rs−gr)vᵢ − Δh₀,
    Qᵢ = s uᵢ²−g uᵢvᵢ+r vᵢ².

For profiles k,l put E_kl=s(uₖ−uₗ)²−g(uₖ−uₗ)(vₖ−vₗ)+r(vₖ−vₗ)². Their squared distance is B² E_kl/Δ. For the chosen distinct internal pair E=E_ij>0 and B²=w/E with w=aΔ. The common-level equation for any other profile k implies

    E (Lᵢ−Lₖ)² − w (Qᵢ−Qₖ)² = 0.

We allow both square-root signs in this first sieve. Two outsider profiles k,l in the same child must satisfy a E_kl−u E=0 for some u∈{1,3}. Across children put A=w(E_kl−Qᵢ)−N₀ E. Equality to the squared label with index h∈{0,1,t} implies

    A²−w E(Lᵢ+Δh)² = 0.

The first and last tests have degree at most four in t; the internal test has degree at most two.

## How the finite computation covers exceptional and moving configurations

For each base i,j,a enumerate every irreducible factor over Q of the common-level polynomials that are nonzero. All other values of t allow only the profiles whose common-level test vanishes identically. For this latter set also enumerate the irreducible factors of every nonzero pair compatibility polynomial. Outside the union of these finite root sets only the identically zero tests can pass. The script checks this last generic stratum explicitly in every base case. It never passes the six-site child test. This accounts for positive-dimensional profile families such as the six permutations around the equilateral child.

At a particular nonzero factor f, a necessary test may hold only if f divides its polynomial. Division and remainder for this step use integers of arbitrary size. For each admissible profile pair record its two possible edge statuses: internal, interchild, or both if both squared tests vanish. Backtracking chooses six profiles including the base pair, assigns exactly three nonempty child classes of size at most three, keeps the base endpoints together, and requires the correct allowed status for all 15 pairs. The unlabeled classes are introduced in order of first appearance. This relaxation cannot reject a physical configuration.

The factorization routine removes rational linear factors by the rational root test. A remaining factor of degree two or three is irreducible. For a quartic it also tests factorizations (aT²+bT+c)(dT²+eT+f). Leading and constant factors are enumerated over their signed divisors. The cubic and linear coefficients give two linear equations in b,e. If these are dependent, the quadratic coefficient fixes be and the remaining divisors are enumerated. These are all possible rational factorizations by Gauss's lemma. Zero constant terms are stripped separately.

The squared test can admit the wrong sign. The last pass restores B>0 exactly. The surviving factors are linear or one of T²+4T+1, T²−6T+6 and 6T²−6T+1. The script verifies their displayed complete root lists by direct substitution; every root belongs to Q(√3). For each real t>1 it compares expressions U+B V using sign(U), sign(V) and sign(U²−(w/E)V²) when the first two differ. The three level bounds, all 27 common-level equations, and all actual pair labels are then tested without squaring ambiguities. Exact Q(√3) values are integer coefficient pairs with a positive common denominator. Each output palette is explicitly compared with both prescribed triples; any other surviving palette stops the verifier.

| Internal triangle squares | Noncoincident base choices | Generic cases surviving | Algebraic base/factor choices | Roots t>1 checked | Physical rational / quadratic choices |
|---|---:|---:|---:|---:|---:|
| 1,1,1 | 696 | 0 | 72 | 69 | 9 / 3 |
| 1,1,3 | 696 | 0 | 29 | 29 | 3 / 0 |
| 3,3,1 | 696 | 0 | 0 | 0 | 0 / 0 |

The counts are labeled base choices, not configuration counts. Run `node two-gaps.mjs` and compare its standard output with `two-gaps.json`. The classification is a conventional proof with an exact executable certificate. The subsequent underfull-color bound and the preceding valuation reduction are separate from this computation.

## Cross-check against previous work

The original argument by the W50 root uses the nine-point catalogue of alonamit1729/planar-distance-sets at f60293a1805d5574a842e128c09d9d1d884dc78c. An independent replay of the W50 f0f937ff verifier read the original L9 and solutions9 blobs 1af9e30a2612fa9bbd7264b56d7a6e232ee03d31 and 5ce4dbc4d289fea9be3faa707068c88035da2a5d. The 635 patterns give precisely (3,[3,4]), (61,[3]), (123,[1]), (330,[2]). Its final physical check finds 592 maximum-edge anchored subsets in the quadratic palette, with both extreme quadratic spoke lengths universally sparse. The accompanying original-catalogue-replay.json contains that separate computation's complete output.
