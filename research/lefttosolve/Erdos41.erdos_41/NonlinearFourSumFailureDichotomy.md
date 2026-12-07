# A linear or maximal-order nonlinear discrepancy on cubic candidates

Let \(A=(a_i)\) be any hypothetical infinite ordinary \(B_3\) row with \(a_i\le Di^3\), colored by rank parity. Let \(R\) be a nonzero reduced unital commutative ring. Assign each site a different \(t_i\in R\). For a true physical four-sum comparison with two sites of each color on each side, a *linear failure* is inequality of the corresponding \(t\)-sums. Count its support just once after canceling shared sites. Let \(L(n)\) be the number of distinct failed supports in the first \(n\) sites. Let \(P\in R[X]\) have fixed degree \(e\ge2\) and invertible leading coefficient. Then
\[
 \limsup_n L(n)/n=\infty\qquad\text{or}\qquad
 \liminf_n n^{-5}\#\{\text{failed }P(t)\text{ comparisons on the first }n\}>0.
\]
If \(L(n)\le Cn\) eventually, the second lower bound can be taken in terms of \(D,C,e\), with only the starting rank depending on the marking and row. Its witnesses use eight distinct sites. At most a bounded absolute number of ordered tests have any one support, so the nonlinear conclusion holds up to constants for support counts too. The total count \(O(n^5)\) is the natural maximum: after five slots are fixed an equality of four-sums between different words determines all the remaining three primitive slots up to permutation by \(B_3\).

## Preserving the linear test on one dense restriction

A nontrivial physical comparison on a \(B_3\) row first cancels to distinct signed support and has no common value on its two sides. The signed integer coefficients are nonzero, have magnitudes at most four, and their total positive and total negative magnitudes are both at most four. For each support size \(k\le8\), any prescribed \(k-1\) ranks have only boundedly many completions, uniformly over the row and the marking. Choose the signs and multiplicities and solve the remaining nonzero-coefficient integer equation. Thus the failed supports satisfy the hypotheses of the ordered alteration in [LinearCollisionDensity.md](LinearCollisionDensity.md).

If \(L(n)\le Cn\) eventually, choose the sampling probability \(p>0\) there small enough that \(Cp^2<p/8\). The independent sample retains \((p/2+o(1))n\) sites of each original parity. The number of removed vertices in each whole prefix is at most \((Cp^2+o(1))n\), by the same deletion of the largest vertex of each sampled failed edge. Both colors therefore have positive lower rank density even after the deletion. The resulting subrow has positive lower density among the original ranks, is itself cubically bounded with constants controlled by \(C,D\) after a finite start, and satisfies the mixed linear test exactly. The parity colors here continue to refer to the original row.

## Passing to a characteristic-zero specialization

Use the integral mixed four-sum group \(G\) of the surviving row. It is finitely generated; its images of sites in free integral coordinates satisfy \(u(a)=av+O(1)\). Let \(H\) be the rational-slope subgroup defined in [FiniteFieldParabolaModelHorizon.md](FiniteFieldParabolaModelHorizon.md). The projection of the site set into \(G/H\) is finite. The exact marking gives an additive homomorphism \(f:G\to R\). The set of its values on the surviving sites is infinite by injectivity. Therefore at least one \(h\in H\) has \(f(h)\) of infinite additive order: otherwise the image of the finitely generated \(H\) would be finite and then the site image would be finite.

The localization \(\mathbb Q\otimes_{\mathbb Z}R\) is reduced, and \(f(h)/1\) survives in it by the infinite additive order. Choose a prime ideal that omits this nonzero element and pass to the fraction field of its residue domain. The resulting unital map \(R\to K\) goes to a characteristic-zero field, retains \(f(h)\ne0\), and preserves the nonzero leading coefficient of \(P\). A ring of positive characteristic cannot have such an infinite-image exact additive labeling in the first place.

In the real coefficient space of \(K\), the specialized marking has \(f(u(a))=aw+O(1)\) as in the preceding paper. If \(w=0\), all of its rational scalar coefficient forms annihilate \(v\), hence annihilate \(H\), contrary to the choice of specialization. Thus \(w\ne0\). Select a fixed real coefficient functional on the product space, normalized to take value 1 on \(\operatorname{lc}(P) w^e\ne0\). On the values \(P(f(u(a)))\) it equals \(a^e+O(1+a^{e-1})\). Any detected inequality after either specialization was already an inequality in \(R\).

Apply the high-driver/low-donor proof of [RainbowPowerCovariance.md](RainbowPowerCovariance.md) to the surviving row. To keep the two prescribed original colors, choose a most frequent high-driver color in the last half of each surviving prefix. For old roles use one of that color and two disjoint equally sized groups of the other color from the old prefix. Both are available uniformly at positive density, and a subsequence fixes the driver color in the compactness argument if needed. All density, Frostman and translate-packing estimates in the proof persist with these fractions. There are \(\gg n^5\) comparisons with their power difference \(\gg n^{3e}\); terminal rank is comparable in the retained and original rows. The coefficient error over an eight-site comparison is \(O_{A,t,P}(n^{3e-3})\). Every such comparison at sufficiently large ranks fails the \(P(t)\) test. This proves the dichotomy. If an initial additive constant is required to bound the retained row's price, the high- and low-rank arguments only use fixed positive fractions of ranks tending to infinity, where the price constant is already controlled.

## Three explicit finite mixed examples

Use only the even/odd rank \(2+2\) comparisons in the first fourteen sites of each previously checked rank-16, 19 and 20 witness. Index starting at zero for the ledger (switching the two color names has no effect). In each case the integral mixed comparison group is \(\mathbb Z^3\): two color intercepts \(\alpha,\beta\) and one common slope \(v\). The universal algebra imposing the same comparisons on both parameters and their squares is exactly
\[
               \mathbb Z[\alpha,\beta,v]/(2v^2,\ 2(\beta-\alpha)v).
\]
For the linear computation, project the integer kernel of color counts and physical sum onto all coordinates except \(0,1,2\). The two counts determine the first two omitted coefficients once the third is known. The physical equation gives one congruence modulo \(a_2-a_0\); it has full index \(a_2-a_0\) since the within-color physical differences have gcd one. The selected eleven true mixed comparisons have precisely that projected absolute determinant; they therefore span the integral kernel, in every characteristic. For the quadratic computation the two relevant coefficients on any relation vector \(r\) are \(2\sum_{\rm odd} r_i a_i\) for \((\beta-\alpha)v\) and \(\sum_i r_i a_i^2\) for \(v^2\). After both are divided by 2 the gcd of their two-by-two minors is one. This proves the ideal formula integrally.

| Starting witness | Mixed comparisons to sum-fiber representatives | Signed projected determinant | Class sizes | Forced unordered pairs |
| --- | ---: | ---: | --- | ---: |
| Rank 16, first fourteen | 31 | −18 | 5, 2, 3, 4 | 20 |
| Rank 19, first fourteen | 20 | −8 | 4, 3, 2, 5 | 20 |
| Rank 20, first fourteen | 22 | −8 | 4, 3, 3, 4 | 18 |

The four reduced classes are the pair of rank parity and physical-value parity. All differences within a class have square zero. Characteristic two simultaneously realizes all four classes by taking two intercepts in different cosets of the prime field in \(\mathbb F_4\), and slope 1. The unrestricted algebra still distinguishes all fourteen sites through its nilpotent elements. These examples use precisely the mixed constraints of the general theorem. They do not bound its uniform horizon for other rows.

Run \`node verify_mixed_parabola_fourteen.js\` in this folder to enumerate all 560 triple labels per row and both integral lattices. The exact determinant choices and arithmetic results are in [the receipt](receipts/mixed-parabola-fourteen.json).
