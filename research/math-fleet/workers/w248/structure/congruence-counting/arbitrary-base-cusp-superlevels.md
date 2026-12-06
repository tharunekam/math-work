# Original signed upper tails on parabolic tubes at arbitrary base matrices

The base matrix g below may be **any** element of the original congruence group. It need not be short, diagonal, central, or represented by a small integral matrix. At a proportion 1−O(n^(−δ)) of bases the separation condition holds simultaneously for **all n phase positions**, on growing numbers of both integer- and reciprocal-index tubes. When the actual signed superlevel is covered, this proves its consecutive rank comparison at every n≥4 and radius j≥6, without an upper bound on its population. The distance in this assertion is always from the original identity.

Use the sections H of integer-cusp-rays-and-signed-superlevels.md. They are I, T^k S at integer indices k, and S T^k S at reciprocal indices |k|≥3, with the same adjacent target sections as in that paper. Around each H use chosen centers

    H g T^k,  k mod n,

and their right balls of radius r. Multiple different choices of g are allowed if the target regions from distinct bases are disjoint. Points above the same projective point must receive the same assignment. Require n>α^(2r+3)+1 with α=((3+√13)/2)^(1/4), and projective disjointness of the radius-(r+1) target balls attached to distinct (base,section) labels. Intersections among the phase balls for one label are unconstrained. Left multiplication by the required physical marks sends H g T^k exactly to the next section times g T^k; this is why g sits between the section and the parabolic phase. Relative to g, the cusp directions are transformed first columns, generally different from the original integer slopes.

For any such covered part X of the superlevel at j, take each paired fiber in full whenever it is selected. Put m=|X|, s the number of split fibers in X, and t the number of its signed points at depth strictly above j. Split fibers may be assigned to **any** of the occupied sections, including the reciprocal ones. Its closed physical bilateral neighborhood satisfies

    14788·#N[X] ≥ 29975m − 8019s − 7394t.                           (1)

If X is the whole upper tail this gives

    14788(g_(j−1)−g_j) ≥ 399m+7394t−8019s.                        (2)

In particular full coverage forces g_(j−1)≥g_j. If t>0, the all-level small-superlevel theorem already covers m≤31. At m≥32, t≥1 and s≤4, the right side of (2) exceeds −14788. If t=0 the genuine all-level terminal result covers m≤42. At m=43 the number of split fibers is odd and at most three. At m≥44, already 399·44−4·8019=−14520>−14788. The comparison follows by integrality in each case. For a paired terminal (2) gives the strict quantitative bound 14788g_(j−1)≥15187g_j. Each of these conclusions concerns an actual original superlevel satisfying the geometric coverage condition.

## Signed assignments and the population proof

In every single H g tube the cyclic quotient ⟨Tⁿ⟩\Γ faithfully records the right neighborhoods of the selected phases by the same short-word translation test as at the identity. In each target write m_i for its source population, s_i for its split fibers, and t_i for its signed points from paired fibers of projective depth above j. The right contribution R_i satisfies

    4R_i ≥ 7m_i−3s_i−2t_i.

For the paired part use the proved partially exposed inequality 4N≥5X+2E. All projected points of depth j descend two right steps to distance two from the whole paired projection. A split point is −T^k in **original** coordinates, with positive depth |k|_n=j−1 or j−2. It contributes its inward right translation neighbor of projective depth below j−1. These neighbors are distinct across all split points and are absent from every paired right neighborhood. The move stays in the target region of the source whatever the matrix g or the section used in its assignment. The S-image of a source containing s_i split fibers also supplies m_i+s_i distinct signed points via the two physical S marks.

In the following list λ=7/4. At infinity use its right contribution. At zero take right share 2673/3697 and the rest of the incoming S image from infinity. In each first integer region take right share 2289/3697 and the rest of the incoming translated zero region. Farther down each integer half-line take right share 209/3697 and the rest of the preceding source copy, with right share 57/3697 at its reciprocal target and the rest from the current integer. Add the two external translations of each occupied reciprocal point. After scaling by 14788, the total coefficient on **each** source population is exactly 29975. For instance a farther integer receives 1463 from its right image, 13952 from the next integer target and 14560 from its reciprocal target. A reciprocal source receives 399 from its right image and 29576 from its two disjoint outer translations. The simplex of populations can have arbitrarily long and arbitrarily unequal tails.

The net cost of a singleton at infinity is 11091−4096=6995 after credit for its second S image. At zero the cost is 8019, at ±1 it is 6867, and at the farther integer and reciprocal positions it is at most 627 and 171, respectively. All right shares are at most one, so a deeper point costs at most 14788/2=7394. Summing gives (1), including across disjoint bases. TranslatedCusps.lean formalizes the inequalities for arbitrarily long lists and nonnegative integral populations, giving every individual site its own split and deeper counts.

## An arithmetic test requiring only the first column of a proposed base

Let L=F⁻¹H for distinct target **sections**, and let v=(x,y) be the primitive first column of the base g. The lower-left entry of g⁻¹ Lg is

    q_L(v)=det(v,Lv)=L₂₁ x²+(L₂₂−L₁₁)xy−L₁₂ y² (mod n).

Put Z=α^(2r+3). If |q_L(v)|_n>Z for every such pair, the complete target tubes are disjoint **for all possible phases at once**. Indeed a meeting requires a word W of length ≤2r+2 reducing to T⁻ᵏg⁻¹LgTˡ up to sign. Its lower-left entry remains ±q_L(v) independently of k,l, whereas every entry of W has magnitude at most Z. No division in the residue ring is used. If the sufficient quadratic tests fail, exact finite-word tests can still establish disjointness of the phases actually used.

For indices of magnitude at most K≥1 the number of target sections is O(K+1) and every entry of a section is O(K+1). Uniformly for every large modulus the exceptional fraction of all base first columns is at most

    (K+1)^14 n^o(1) · O((Z+1)/n + 1/√n).                        (3)

Thus a fixed gap below r=(1/(2 log α))log n, about 1.67397 log n, allows a power-growing number of integer and reciprocal indices as well as arbitrary, simultaneous use of all phase positions. For example if Z≤n^(1−η), any K≤n^κ with 14κ<min(η,1/2) gives a power-saving exceptional density. The assertion describes admissible charts, and makes no equidistribution assumption about the actual terminal or higher ranks.

Here are the details of (3). For a fixed nonscalar section difference L the discriminant of q_L is Δ=(tr L)²−4. It has magnitude O((K+1)^4). If Δ≠0, at every prime not dividing Δ the gradient matrix is nonsingular modulo p. Every primitive solution modulo p has a nonzero derivative and there are at most 2p solutions to q_L=b modulo p (the elementary degree-two polynomial count). Each solution lifts in at most p choices at each further level for fixed b, so there are at most 2p^e primitive pairs modulo p^e. At a prime dividing Δ with h=v_p(Δ), at least one partial derivative at a primitive pair has valuation ≤h, by the adjugate identity for the gradient matrix over the integers. This applies to any integral representative with at least one p-unit coordinate. Fix the other coordinate and split the chosen one into classes modulo p^(h+1). Two solutions in one class whose chosen derivative has valuation ≤h differ by a multiple of p^(e−h), since their polynomial difference factors into their difference times the derivative plus a quadratic correction. Consequently there are at most 2 p^(2h+1) p^e pairs (a harmless overestimate also for e≤h+1). The product of the extra bad-prime factors p^(2h+1) is at most |Δ|³. Chinese remaindering gives at most n^(1+o(1))·O((K+1)^12) primitive pairs per b. Sum over the at most 2Z+1 small residues.

If Δ=0 then q_L=C(ax+by)² for fixed coprime integers a,b and nonzero integer C of size O((K+1)²). To see the integral normalization, take a primitive integer linear form spanning the rational square and use the fact that its squared coefficients have gcd one. Every residue of ax+by has exactly n preimages before imposing primitivity. At p^e the number of square roots of z is at most 4√gcd(z,p^e): split off the valuation, use at most four unit roots at p=2 and two at odd primes, and include z=0 directly. Dividing out gcd(n,C) costs at most |C| in the root count. For nonzero b with |b|≤Z, sum √gcd(b,n) by divisors; the positive sum is at most Z times Σ_(d|n)d^(−1/2)≤Z·n^o(1). The zero residue contributes √n. This gives O((K+1)²)n^(1+o(1))(Z+√n) pairs for the whole small interval in the parabolic case.

There are at least n²/2 primitive modular columns: the product of (1−p⁻²) divides out fewer factors than the full telescoping product over every integer k≥2, which equals 1/2. Each primitive column has exactly n completions to determinant one. Summing over O((K+1)²) section pairs proves (3), for arbitrary composite moduli as well as primes.

Finally M independent bases can be used simultaneously. Within bases apply (3). Between distinct bases the relative matrix g₁⁻¹ F⁻¹H g₂ is uniform on the projective quotient. A single specified lower-left residue before global sign has at most n compatible first columns and each has n completions. Thus the exceptional fraction of tuples is bounded by M times (3) plus O(M²(K+1)²(Z+1)/n). Outside this set all target regions from all bases are disjoint for every choice of longitudinal phases, and the same signed comparison applies after summing their populations.

## Signed replay at 96 levels

The finite test reconstructs the original signed depths, compares every coefficient with the separate archival CSV, and retains complete physical upper levels. It uses the true modular word ball, rather than the sufficient quadratic clearance criterion, to test the target centers at radii 0, 1 and 2, including non-generic choices. With the documented limit of 160 selected points it tests 241 complete superlevels at n=4 through 99, including 145 nonterminal comparisons. It certifies 22 comparisons; nine of these were not certified by the corresponding identity-base search. Allowing translated bases improves 63 lower neighborhood counts. At n=31, j=21 the actual tail has 24 points, with 20 at j and four deeper. The base diag(2,16), width one, radius one covers 20 points and supplies 44 distinct physical neighbors, enough to conclude g₂₀≥g₂₁=20 without using the independently counted g₂₀=94. This is a finite verification of the transfer on a true nonterminal rank. Most of the tested nonterminal tails are not certified by this restricted search.

The predecessor file IntegerCuspRays.lean also has a completed native stock Lean 4.33.1 replay. Its eight exported declarations report only propext and Quot.sound. The exact source and object hashes and complete diagnostic output are in integer-cusp-rays-native.json. The kernel status of TranslatedCusps.lean is tracked separately.
