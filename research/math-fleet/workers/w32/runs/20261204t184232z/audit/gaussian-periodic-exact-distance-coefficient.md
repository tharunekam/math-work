# Exact Gaussian distance coefficient for fixed periodic point sets

Worker w32 / Erdos661.erdos_661. Ordinary proof, not Lean-verified. This treats actual plane cross-distances of complete scaled Gaussian-lattice windows with fixed periodic restrictions, including correlations between location and residue. It does not prove or refute the root theorem, cover the onset for moduli growing with radius, or assert novelty.

## 1. The coefficient and a sharp disjoint example

Put O=Z[i], N(z)=z z̄. Fix m≥1; for each a,b∈O/mO let U_a,V_b⊂C be bounded open sets, possibly empty. Form

    A_T={x∈O : x/T∈U_(x mod m)},     B_T={y∈O : y/T∈V_(y mod m)}.
    d_U=m⁻² Σ_a area(U_a),             d_V=m⁻² Σ_b area(V_b).

Set M=m² if m is odd, M=2m² if m is even (M=1 for m=1). For each a,b define the finite subset of Z/M

    E_ab={N(w) mod M : w∈O/MO, w≡a−b mod m}.

For each c mod M form the bounded real set
    W_c= ⋃_{a,b : c∈E_ab} { |u−v|² : u∈U_a,v∈V_b } ∩ (0,∞).

Let S be positive integers represented by two integer squares, K₀ its Landau–Ramanujan constant, and Ω_M(c) the limiting proportion of S in residue class c mod M. The set W_c is open in (0,∞); complex squaring of radius is a submersion away from 0. With all data fixed, for k_T the number of distinct ordinary (or squared) distances from A_T to B_T,

    liminf k_T √log(T²)/T² ≥ K₀ Σ_c Ω_M(c) |W_c|.                    (1)

If every W_c has boundary of Lebesgue measure zero, the limit exists with equality. Bounded open semialgebraic windows suffice. Window boundaries of zero area give #A_T~d_U T², #B_T~d_V T² when d_U,d_V>0. Deleting o(T²) points from either color does not affect (1) or the matching upper bound. For d_U=d_V>0 one can balance by such deletions. Require A_T,B_T disjoint for a bipartite construction (e.g. U_a∩V_a is empty for every a). Even allowing correlated windows and residue classes, the coefficient has the unconditional bound

    Σ_c Ω_M(c) |W_c| ≥ (4/π) √(d_U d_V).                             (2)

This is sharp even for disjoint balanced colors: in the same unit open disk choose U_0 and V_(1+i) modulo 2, leaving all other windows empty. Both densities are π/4. The locally admissible positive sums of two squares are exactly those with v₂(n)=1: both coordinates odd imply n≡2 mod4, and every representation of a number in S with v₂(n)=1 has both coordinates odd. Their Ω-weight is 1/4. The physical squared-radius interval has length 4, giving

    k_T √log n / n → 4K₀/π,      n~πT²/4

after balancing. For a configuration at every sufficiently large integer n one can take T=2√(n/π)+C with a sufficiently large absolute C: disk counting in each coset has error O(T), or use fixed square cells of bounded covering radius. Retain n points of each color; only O(√n) are deleted. No coefficient below this positive value is attainable by changing fixed Gaussian periodic patterns and then taking the radius far enough to realize each pattern's limiting coefficient. The argument does not bound a simultaneous preasymptotic sequence m=m(T).

## 2. A finite exact local test, including 2

Fix n∈S, p^e∥m, and a residue d∈O/p^e. The following are equivalent: (i) there is z∈Z_p[i] with Nz=n and z≡d mod p^e; (ii) there exists w in the same residue with Nw≡n mod p^h, where h=2e for odd p and h=2e+1 for p=2. Necessity is immediate. For d=0, (ii) implies p^(2e)|n. Since dividing by p^(2e) does not change the even-valuation criterion at inert primes, n/p^(2e)∈S. Multiplying a Gaussian representation by p^e gives (i).

For d≠0 choose a coordinate x of an integral lift w having v_p(x)≤e−1, and fix its other coordinate y. For f(X)=X²+y²−n, write r=v_p(2x), so r≤e−1 for p odd and r≤e for p=2. The residual f(x) is divisible by p^h with h>2r and h−r≥e. The ordinary simple Hensel iteration corrects x by multiples of p^(h−r), preserving its mod-p^e residue. Explicitly at precision l≥h choose a correction p^(l−r)t killing f modulo p^(l+1); the linear coefficient divided by p^r is a unit and 2(l−r)≥l+1. The corrections converge in Z_p and do not change r. This proves (i). CRT now gives c∈E_ab for c=n mod M if and only if there are independent exact local representations at every p|m in the specified residue a−b. No assertion that an arbitrary modular norm of a unit already lifts at the original modulus is used. The assumption n∈S is used for the singular zero residue.

## 3. Typical simultaneous ray and angle realization

For each fixed ε>0 and m, all but o(S(X)) of the n∈S up to X have the following property, simultaneously for all their compatible mod-m differences d: the Gaussian numbers x with Nx=n, x≡d mod m have directions forming an ε-net of the entire unit circle. Here ε can be any fixed angular tolerance. In particular the finite test in §2 becomes sufficient at almost every represented integer, including when n is not coprime to m.

Write δ(y)=y/ȳ. Take a sufficiently fine finite angular net. For each pair consisting of an invertible Gaussian residue ρ mod m and a net angle, take split rational primes ℓ∤2m with a Gaussian prime y over ℓ, y≡ρ mod m, and arg δ(y) sufficiently near that angle. Each such set has divergent reciprocal sum. Indeed, inside the desired half-angle sector choose a small open planar disk in every dilated dyadic norm annulus. Mitsui's Gaussian prime element theorem with a residue condition, e.g. Kai [2, Th. 1.2.1 or 3.1.1 at fixed modulus], gives ≫Y/log Y prime elements in norm [Y,2Y] in these disks for large Y. Inert prime elements have norm a rational square and contribute O(√Y); each split rational prime has at most eight Gaussian generators over it. Thus the reciprocal sum diverges in disjoint dyadic annuli. Conditions on the actual generator y, not on its unmarked ideal, avoid an ambiguity by Gaussian units. At modulus one omit the vacuous residue condition.

One may assign disjoint infinite subfamilies with divergent reciprocal sums to these finitely many requirements: cycle through them repeatedly, removing only finitely many previously chosen primes per step and choosing fresh finite blocks of reciprocal sum ≥1. For any finite set P of distinct split primes, the relative proportion in S of n divisible by every ℓ∈P tends to ∏ℓ⁻¹, since n/(∏ℓ)∈S iff n∈S when divisible. Landau's asymptotic and finite inclusion–exclusion give the limiting proportion avoiding P as ∏(1−1/ℓ). Exhaust each subfamily, then take the finite union bound over requirements. Thus, outside o(S(X)) exceptions, n has at least one prime coupon for each requirement. Choose one and its certified generator y for each; the chosen rational primes are distinct.

Fix a compatible d and choose the local exact representations z_p from §2. Factor n in the Gaussian PID. At split p|m allocate the two prime factors in a Gaussian representation x exactly as in z_p's two local coordinates; their valuations add to v_p(n). At each chosen coupon ℓ allocate all of its exponent to ȳ. These choices involve disjoint rational primes. Allocate other split factors arbitrarily; the inert and ramified valuations are forced. This gives x∈O with Nx=n. The ratio z_p/x is a unit of norm one in the local quadratic algebra: at split p the valuations match in both factors, and at inert or ramified p the norm determines the single valuation.

At odd split p a norm-one unit (t,t⁻¹) is δ((t,1)) with unit preimage. At odd inert p every norm-one unit λ=δ(y) in Q_p(i): take y=1+λ if λ≠−1, or y=i if λ=−1; divide y by a power of the rational uniformizer p to make it a unit. At 2 use the same formula in Q₂(i), then write y=(1+i)^j y₀ with y₀ a unit. Since δ(1+i)=i we get λ=i^j δ(y₀). A single global unit u=i^j therefore makes z_p/(ux) equal to δ of a local unit at every p|m: the odd-place arguments apply to the new ratio as well. If 2∤m take u=1. This check is essential; the finite unit norm kernel at 2 need not be the image of δ on local units alone.

CRT the local preimages modulo p^e to one invertible residue ρ mod m. For every angular target choose among the prepared coupons for this same ρ one whose δ(y) rotates ux sufficiently near the target angle. Then

    x′=ux·y/ȳ ∈O,      Nx′=n,       x′≡z_p mod p^e for all p^e∥m.

Integrality follows from the forced conjugate allocation. Nonunit residues of x present no problem: equality of the local unit multipliers modulo p^e implies equality of their products with integral x mod p^e. This proves joint angle and ray saturation. Its exceptional set for fixed ε,m is independent of the requested local residue and angle.

## 4. From typical norms to actual pairs of endpoints

At each c exhaust W_c by finite unions of compact intervals C⊂W_c. For every s∈C choose compatible residues a,b and centers u∈U_a,v∈V_b with |u−v|²=s>0. By openness, slightly changing the length and direction of u−v keeps the difference inside a neighborhood admitting endpoint pairs with positive interior margin on both sides. Explicitly choose balls about u and v inside the two windows. For a nearby difference w one has a ball of points p in U_a with p−w∈V_b, with radius bounded below on a small open neighborhood of u−v. Compactness gives finitely many patches and a common positive angular tolerance ε, margin and radius. The choice may depend on c,C and the fixed windows; there are only finitely many c.

For n∈S with n mod M=c and n/T² in such a patch, choose the residue pair appropriate there. Section 2 supplies exact local representations. Section 3, apart from o(T²/√log(T²)) exceptions in our entire bounded range of n, supplies z∈O with Nz=n, z≡a−b mod m, z/T at the desired direction and length. Choose p≡a mod m with p/T in the common endpoint ball; then q=p−z≡b mod m and q/T∈V_b. There are ≫T² such p in this fixed lattice coset ball, with a constant uniform over the finite cover. The pairs (p,p−z) form a matching between the two labeled copies of the endpoint sets, so o(T²) deletions cannot kill this norm. For each finite interval union C, the fixed-progression Landau asymptotic gives

    #{n∈S : n mod M=c, n/T²∈C} =
       (K₀ Ω_M(c) |C| + o(1)) T²/√log(T²).

Sum over c and exhaust the open sets W_c for (1). Conversely every nonzero cross norm satisfies the indicated local and archimedean tests. For W_c of null boundary, compact outer approximation by finite interval unions and the same progression asymptotic give the upper bound. Distance zero costs at most one value. The square-root map is injective on nonnegative squared distances.

## 5. Arithmetic weights and the numerical lower bound

The classical progression law of Prachar, stated in [1, §1A], gives the proportion of S at any fixed reduced residue c mod L as

    gcd(4,L)/(gcd(2,L)L) · ∏_{p|L, p≡3 mod4}(1+1/p)

if c≡1 mod gcd(4,L), and zero otherwise. Its hypotheses and Landau's leading term are unconditional; do not use the conditional smaller-order race result of [1]. For noninvertible classes, at each prime power p^h∥L with nonzero residue remove exactly its p-valuation, discarding impossible odd inert valuations. For zero residue remove p^h at split/ramified p, or the least even power ≥h at inert p. Dividing by these factors preserves representability and leaves unit conditions at the remaining reduced moduli. The CRT factors are independent: removing split powers or even inert powers preserves the allowed 1-mod-4 odd part at 2; other invertible class changes do not affect local weight. This proves the product law for Ω_L at all fixed prime powers.

For p≡1 mod4 all prime-power weights are uniform. For p≡3 mod4 the weight equals the pushforward of uniform Gaussian coordinates by the norm: at units modulo p^h, each value has (p+1)p^(h−1) preimages (finite residue-field norm and smooth lifts); p|N forces both coordinates divisible by p and hence contributes a p⁻² recursion. At 2 the same pushforward equality holds: a unit residue mod 2^h for h≥2 has weight 2^(1−h) precisely when it is 1 mod4, otherwise zero. Even residues have weight half the weight of half that residue at one lower exponent, on both arithmetic and vector sides. The vector recursion follows from (x,y)↦(x−y,x+y), whose image is the equal-parity pairs and whose kernel has 2 elements. For odd-vector residues the four-root count for odd squares 1 mod8 gives the stated preimage weight (h=1,2 direct). See prior exact derivations [3,4].

At every scalar modulus L, split L=S₀ I where S₀ contains its split-prime powers and I its inert and ramified powers. On O/S₀ the invertible split coordinates identify N with the product map on (Z/S₀)²; on O/I use the uniform norm pushforward μ_I. The finite palette theorem [5] and its weighted version for the split part yield for arbitrary correlated masks A,B⊂O/LO,

    √(|A||B|)/L² ≤ Ω_L(N(A−B)).                                     (3)

For clarity: at fixed split points x,y, let A_x,B_y be fibers modulo I, let d be the split product-difference and D_d the allowed I-colors. If neither fiber is empty, fixing a point in its opposite proves |A_x|,|B_y|≤I²μ_I(D_d). Thus √(|A_x||B_y|)≤I²μ_I(D_d) (trivial for an empty fiber). Apply the split weighted theorem to √|A_x| and √|B_y|; divide by L² and use Ω_L(D)=S₀⁻¹ Σ_d μ_I(D_d). This includes arbitrary powers of all primes, by [5]. Trivial scalar components of modulus one are allowed.

The weighted form of (3) itself now applies to the entire modulus, with positive/zero unequal output weights Ω_L. Explicitly, for any f,g≥0 on O/LO and cap h on the colors such that h(N(x−y))≥f(x)g(y),

    √(L⁻²Σ f² · L⁻²Σ g²) ≤ Σ_c Ω_L(c) h(c).                         (4)

Here is a short proof valid for arbitrary output weights. Normalize Σ f²=Σ g²=1 by separate scalings (the zero-total case is immediate). Write w=f²,v=g² and suppose equal remaining total μ; for positive supports X,Y of sizes a,b, take d=min(a·min_X w,b·min_Y v)>0, s=d/a,r=d/b. Subtract s,r on these supports and subtract √(sr) from h exactly on P=N(X−Y). This keeps the cap nonnegative and valid: for original positive pairs use √((w−s)(v−r))+√(sr)≤√(wv) by ordinary Cauchy–Schwarz; pairs outside original supports have zero product. The new equal totals are μ−d and total support size decreases. By (3), d/L²≤Ω_L(P)√(sr). Finite induction gives μ/L²≤Σ Ω_L h at each original step. Undo normalization for (4).

Apply (4) at L=M, lifting f(x)=√area(U_(x mod m)) and g(y)=√area(V_(y mod m)). For c=N(x−y), W_c contains every positive squared radius of U_a−V_b for these residues. The inverse image under z↦|z|² of a measurable E⊂[0,∞) has area π|E| by polar coordinates, so |W_c|≥area(U_a−V_b)/π. Brunn–Minkowski in R² gives at least (√area(U_a)+√area(V_b))²/π≥(4/π) f(x)g(y) when both are nonempty; the required bound is trivial if either is empty. Taking h=π|W_c|/4 in (4) proves (2). This also explains why a calculation using only vector norm probabilities at split primes would not establish (2).

## Sources and limits

[1] E. Landau, *Über die Einteilung der positiven ganzen Zahlen in vier Klassen nach der Mindestzahl der zu ihrer additiven Zusammensetzung erforderlichen Quadrate*, Arch. Math. Phys. (3) 13 (1908), 305–312; K. Prachar, *Über Zahlen der Form a²+b² in einer arithmetischen Progression*, Math. Nachr. 10 (1953), 51–54; the fixed-progression leading law is as stated with explicit coefficient and unit restriction in O. Gorodetsky, *Sums of two squares are strongly biased towards quadratic residues*, §1A, arXiv:2111.12662v4, https://arxiv.org/pdf/2111.12662v4.

[2] T. Mitsui, *Generalized prime number theorem*, Jap. J. Math. 26 (1956), 1–42; W. Kai, *Notes on Mitsui’s Prime Number Theorem with Siegel zeros*, arXiv:2209.11816v3, https://arxiv.org/pdf/2209.11816v3 , Theorems 1.2.1 and 3.1.1. At fixed modulus its positive convex-sector count is all we need.

[3] audit/palette-crt-weights.md, math-work blob 81e6d569a862a91e1de7237b1a06ebf76de097d0. [4] audit/two-adic-norm-weights.md, blob e24233b1436829c64eae5c6093db7416d0da1b7a. These record ordinary arithmetic identities; their early limitations on the split theorem have since been superseded.

[5] audit/universal-residue-palette-theorem.md, blob 669b3fe7ca20712e8ad7542342f4cfe408a9e0e3, and the w32 checked Lean finite product-palette and weighted transfer. The Gaussian analytic and geometric consequences above are ordinary mathematics, not covered by the finite proof checker.

The exact finite lifting in §2 and the simultaneous ray/angle assertion in §3 have received an independent ordinary check from the Lean-environment worker, including Kai's stated assumptions; this does not imply independent review or Lean verification of the rest of the note.
