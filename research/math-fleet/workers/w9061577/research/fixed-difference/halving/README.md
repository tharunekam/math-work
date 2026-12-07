# A 2-descent certificate on three rationally soluble difference curves

Use the shifted equation
`2j³+z³+Aj−z=N`, where `A=6r²−2` and `N=210768`. For the three even values of r below, an admissible integer witness has odd j,z. The short Jacobian is
`E : V²=U³+aU+b` with `a=6A`, `b=−2A³−27N²+4`.
It satisfies 4|a and b/4 odd. All claims concern only these individual fixed-difference curves.

| r | seed (j₀,z₀) | odd (j,z) mod 16 on curve | residues of 4U | Hensel seed x | v₂(H),v₂(H′) |
|---|---|---:|---|---:|---|
| 84 | (12,−67) | 32 | {8} | 22 | 11,5 |
| 102 | (−534/5,1052/5) | 32 | {8} | 1 | 5,2 |
| 1274 | (1024,−2297) | 32 | {8} | 10 | 12,5 |

For reproduction run `node research/math-fleet/workers/w9061577/research/fixed-difference/halving/check.mjs` from the repository root. The script checks each seed and generator on its exact curve using integer cross multiplication.

## Why every admissible point gives a locally indivisible Jacobian point

Use the tangent-discriminant quartic at the listed seed, as derived in the worker’s `research/fixed-difference/ORIENTED.md` (commit `86bba4adffd8c724d9762ac9af58dad23a302ed7`). Write `t=(z−z₀)/(j−j₀)`, `t₀=−(6j₀²+A)/(3z₀²−1)`, `u=t−t₀`, `q=6j₀+3z₀t₀²`, `v=3z₀²−1`, `h=6z₀t₀`, `h₂=3z₀`, `c=h²+2q h₂−12t₀²v`, `d=2qh−4(t₀³+2)v`.
The map to E gives
`4U=(2q(y+q)+du)/u²+c/3`, where `y=2(t³+2)(j−j₀)+6j₀+3z₀t²`.
Here the denominators of the seed coordinates are odd and both j−j₀ and u are units for every admissible pair. The finite table enumerates every odd solution modulo 16 on each curve. It gives 4U≡8 mod 16, so U is integral and has 2-adic valuation exactly one.

On any nonsingular short curve with a=4a′ and b=4b′ with b′ odd, a finite double cannot have abscissa U of valuation one. Indeed, if (x,y) is its half, then
`4y²U=(x²−4a′)²−32b′x`. When x has negative valuation the valuation of U equals v₂(x)−2, by taking the leading valuation in the curve and duplication formulas. An odd x gives v₂(U)=−2. For even integral x=2u, write y=2v. The curve gives `v²=2u³+2a′u+b′`, so v is odd. Duplication gives `Uv²=(u²−a′)²−4b′u`. The right side is a square modulo four; if U≡2 mod four the left side has residue two. The point at infinity doubles to infinity. Thus no admissible image lies in 2E(Q₂).

## No rational 2-isogeny for any integral r

For every integer r (of either parity), the equation x³+ax+b has no root even modulo eight: for odd x the value is odd, and for even x it is four modulo eight. Here a is divisible by four and b is four modulo eight. Since this cubic is monic, a rational root would be integral, so E has no rational point of order two and no rational cyclic 2-isogeny throughout the entire family. The same argument over the 2-adic integers, together with the leading valuation for nonintegral x, excludes a root over Q₂ as well. This universal result is included in the Lean module.

## The rational torsion subgroup is trivial for every integral r

There is good reduction at both 5 and 7 for every r. The numbers of projective points in the five reductions at 5, in increasing residue order of r, are (5,3,2,2,3). At 7 they are (6,4,4,6,6,4,4). The computations include the identity at infinity and check the appropriate discriminants. At a good prime distinct from a torsion prime ℓ, an order-ℓ rational point injects into the reduced group. Taking the prime 7 excludes every torsion prime other than 2,3,7; taking the prime 5 excludes 7. The previous two-division result excludes 2; the worker’s independently Lean-verified third-division result excludes 3 (verification commit 1b3ee137d44e7b2aa887ab8bc0fb81a05622b3b7). The conclusion uses only good reduction at these two small primes. The Lean module includes the finite discriminant and cardinality checks; the reduction-injectivity implication is the standard theorem for good elliptic reduction.

## Local irreducibility in every prime degree at least five

The same shapes a=4a′, b=4b′ with b′ odd give
`Δ=−256(16a′³+27b′²)`, so v₂(Δ)=8, and c₄=−48a has valuation at least six. Thus the model has potentially good reduction at 2. For any finite extension with good reduction, the normalized discriminant valuation must fall from 8e to zero by an integral multiple of twelve, so 3 divides the ramification index e. For example, for ℓ≥5 the field L=Q₂(E[ℓ]) is such an extension. Indeed inertia on the ℓ-adic Tate module has finite image by potential good reduction; the kernel of GL₂(Zℓ)→GL₂(Fℓ) is torsion-free. The quotient kills all inertia on that Tate module, giving good reduction over L by the Néron–Ogg–Shafarevich criterion.

Consequently the inertia subgroup acting on E[ℓ] has order divisible by three. An invariant line even over the algebraic closure of Fℓ would triangularize the whole local Galois representation. Its two diagonal characters are local Galois characters with 2-primary inertia images, since the inertia image in the local abelianization is Z₂×, a pro-2 group. The unipotent kernel is an ℓ-group. Such an inertia image has order prime to three, a contradiction. Hence the local Galois representation on E[ℓ] is absolutely irreducible for all ℓ≥5, uniformly in r. Together with the individual degree-two and degree-three arguments, the curves E_r have no rational cyclic prime-degree isogeny, and therefore none of any cyclic degree greater than one. This proof is mathematics using local arithmetic theorems; the Lean module checks the polynomial and finite computations described separately.

References: J.-P. Serre and J. Tate, “Good reduction of abelian varieties”, Ann. of Math. 88 (1968), theorem 1, https://wstein.org/papers/bib/Serre-Tate-Good_Reduction_of_Abelian_Varieties.pdf . For the semistability defect as the ramification degree of a torsion field, see “On Galois inertial types of elliptic curves”, §3.2, https://jvoight.github.io/articles/inertial-types-042325.pdf .

## Why the certified generators are local doubles

For a rational generator G with abscissa n/d let
`H(x)=d((x²−a)²−8bx)−4n(x³+ax+b)`. The exact integers in the table satisfy v₂(H(x))>2v₂(H′(x)), yielding a root in Q₂ by Hensel's lemma. The numerators and denominators of the elliptic x-duplication map are coprime on a smooth elliptic curve. Hence the root lifts over the algebraic closure to a point R with [2]R=G, choosing its sign. The abscissa of R is in Q₂, so every Galois conjugate is R or −R. Since G≠−G and G is rational, only R is possible. It follows that G∈2E(Q₂).

For r=84 the native rank and saturation audit has proved rank one, trivial torsion, and odd index of the certified subgroup, in the worker’s `verification/oriented-parity/mw-84.json`. Every rational point P has an odd multiple in the local double subgroup, so P is itself divisible by two locally. The required odd integral pairs therefore do not exist on the r=84 curve. For r=102 and 1274 the native audit gives rank two and only one known independent point. Their displayed cyclic subgroups cannot contain an admissible image. A second independent basis point is required before drawing a conclusion for the full rational group.

`Halving.lean` checks the finite mod-16 forward-image table, the mod-four square test, invertibility of the odd residues, and the exact valuations of H and H′ at the three seeds. The rational chart, the p-adic and group-theoretic argument, and the Mordell–Weil audit are separate inputs. The original height-unrestricted sum-of-three-pyramidal-numbers target remains open here.
