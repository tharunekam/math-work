# Two moving three-row families require at least two new roots under rational reparametrization

Take either signed family (−8,1,2) or (9,1,−3) from six_generic_groups.md, over K=Q(u), with columns (Lᵢ) and (Uᵢ). Let u be any nonconstant rational function of a new rational parameter t. A third column of positive distinct cube roots over Q(t) cannot have any two of its three roots in K. Positivity means that some real specialization has the original and new roots all positive and pairwise distinct. The theorem in particular excludes a third column over K with any numerator or denominator degree. It leaves individual numerical specializations and rational changes acquiring two or three new roots open.

The argument below also gives an explicit coefficient bound for radical lifts of any three moving rows with these nonconstant offsets, once a descending pair’s full generic group and height Gram matrix are known. The comparison by moving elliptic maps parallels the independent proof in highrank_after6/rational-cube-radical.md for a different family. Working on the cover where all three row differences are themselves cubes makes the comparison here directly on the Fermat cubic.

Fix pair positions i<j and let k be the remaining row. Put

    D = Lⱼ³−Lᵢ³,     A = Lᵢ³−Lₖ³,     B = Lⱼ³−Lₖ³ = A+D.

Suppose zᵢ,zⱼ are the two descending roots. Then (zⱼ,−zᵢ)=mP+nQ on E_D, where P=(Lⱼ,−Lᵢ) and Q=(Uⱼ,−Uᵢ) form the full generic basis by six_generic_groups.md. The final radicand is F=zᵢ³−A. If F is zero identically then zᵢ³+Lₖ³=Lᵢ³; division by Lᵢ³ would furnish a rational map from the u-line to the constant Fermat elliptic curve. This forces Lₖ/Lᵢ constant, impossible for these row pairs, as checked directly from their generator functions. If F is nonzero and its cube root becomes rational on the t-line, at most two geometric u-places can have order of F not divisible by three. Indeed the cubic radical cover over the complex numbers, if connected, is dominated by a rational line and therefore has genus zero. Its tame branch count is the genus plus two. A split cover has no branch.

Work over the complex numbers in the smooth projective cover C defined by adjoining the three cube roots of A,B,D. Write h for its degree over the u-line, taking one connected normalization. The extension is abelian of exponent three and has inertia order three precisely at each of the N distinct places where some valuation of A,B,D is nonzero modulo three. Riemann–Hurwitz gives

    2g(C)−2 = h(−2+2N/3).

Write δ³=D, α³=A, β³=B. On the constant Fermat curve E₀ with model v³−w³=1 choose its origin at (1:1:0). Consider the maps

    S = (zⱼ/δ,zᵢ/δ),       R = (β/δ,α/δ),
    ν(v,w) = w³,            ρ(v,w) = (ωv,ωw).

The covering ν has degree nine. It is unramified outside the values 0,−1,∞. The automorphism ρ fixes the origin and satisfies 1+ρ+ρ²=0 as endomorphisms. Also ν(S)−ν(R)=F/D.

Call a base place bad when A/D or B/D has a zero or pole. These are exactly the places where ν(R) assumes 0,−1,∞. Let sᵣ count the bad places ramified on C and sᵤ the remaining bad ones. The preimages of the bad base places, together with the two possibly exceptional places of F, have cardinality at most

    h(sᵣ/3+sᵤ+2).

For b=0,1,2 let H_b=S−ρᵇR. At a zero of H_b outside this set the value of ν is finite and unramified. The multiplicity of that zero equals the vanishing order of ν(S)−ν(R), by a local coordinate on E₀ and the smoothness of the elliptic difference map along the diagonal. That order is divisible by three. A nonconstant H_b has total ramification 2g(C)−2. For every point in the zero fiber of multiplicity e one has e−1≥2e/3 outside the exceptional set, and e−1≥2(e−1)/3 on the exceptional set. It follows that

    deg H_b ≤ 3g(C)−3 + h(sᵣ/3+sᵤ+2).

The same inequality holds for constant maps by assigning degree zero. The degree pairing for maps into E₀, taken modulo constant translations, is quadratic. Adding over the three ρ-conjugates gives Σ deg H_b = 3(deg S+deg R). On composition with ν, the degree identities are 9 deg R=h H(A/D) and 9 deg S=h H(w_S), with w_S=(zⱼ³+zᵢ³)/D=1+2ν(S). Here H denotes rational-function degree. Thus

    H(w_S) ≤ 9(N−1+sᵤ+sᵣ/3) − H(A/D).

The exact support counts include infinity. For finite places the code obtains their geometric cardinalities as the degrees of squarefree polynomials. In particular the ramification set comes from the factors of A,B,D with valuation not divisible by three, and the bad set from the supports of A/D and B/D. The intersection degree gives sᵣ. The Gram form for H(w) on E_D is quadratic by the degree identities above, applied to the constant curve after adjoining δ. Its diagonal and mixed entries follow by evaluating the exact ordinate rational functions at P,Q,P+Q.

| Family | Positions i,j | N | sᵣ | sᵤ | H(A/D) | H(w_S) cap | Gram matrix | m²+n² cap |
|---|---|---:|---:|---:|---:|---:|---|---:|
| −8,1,2 | 1,2 | 390 | 390 | 62 | 192 | 5037 | (189,0;0,189) | 26 |
| −8,1,2 | 1,3 | 390 | 390 | 62 | 192 | 5037 | (192,−12;−12,192) | 27 |
| −8,1,2 | 2,3 | 390 | 390 | 62 | 192 | 5037 | (12,−3;−3,12) | 559 |
| 9,1,−3 | 1,2 | 459 | 432 | 72 | 216 | 5850 | (243,0;0,243) | 24 |
| 9,1,−3 | 1,3 | 459 | 432 | 72 | 216 | 5850 | (243,0;0,243) | 24 |
| 9,1,−3 | 2,3 | 459 | 432 | 72 | 216 | 5850 | (27,0;0,27) | 216 |

For each signed coefficient pair of norm from two through its cap, the missing radicand has at least three distinct geometric branch places in characteristic zero. Each row of the six TSVs gives a prime p, three distinct finite residues u, and three nonzero derivatives of the reduced rational function. The search used finite differences modulo p². An independent PARI program evaluates the sections by native elliptic multiplication in u₀+ε over Fₚ, and extracts the constant and linear coefficients. It verifies every certificate and the entire set of signed coefficient pairs. The six counts are 84,84,1752,64,64,668, for a total of 2,716 cases and 8,148 independently checked derivatives. The largest prime is 491.

Here is the specialization argument for those certificates. At the Gauss valuation over p the displayed Fermat gaps are units because their reductions in Fₚ(u) are nonzero. Smooth elliptic reduction respects the group law, including multiplication, and the computed finite coordinates give the reductions of the corresponding generic sections. Substitution u=u₀+ε embeds Fₚ(u) into the Laurent series field; the affine radicand has constant term zero and nonzero linear term at each of the three centers. In particular its generic reduction is nonzero and has divisor order one at each center.

For any rational function, the divisor order of its nonzero primitive Gauss reduction at a geometric residue point is the sum of the characteristic-zero divisor orders in that residue disk. To see this, split numerator and denominator over a finite p-adic extension, factor their homogenizations into primitive integral linear factors, and reduce those factors, retaining multiplicities and then subtracting denominator contributions. This accounts for collisions of zeros and poles in a disk and for the point at infinity. Each of the three disk sums here is one, so each disk contains a characteristic-zero place at which the order is nonzero modulo three. The three disks are disjoint. This proves the needed lower bound on branch places without an assumption about the multiplicity or sign of any single lifted divisor point.

Norm zero gives the point at infinity. At norm one the two positive basis points are the old columns, whose third roots must be their old rational roots by uniqueness of a real cube root. Negating one of the two signed Fermat points exchanges and negates the two unsigned roots, making both negative wherever the original six roots are positive. This accounts for all rationally descending pairs.

From global_after6 run

    LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu ../elliptic/runtime/usr/bin/gp -fq -s 256M all_axis_bound.gp
    for f in 0 1; do for i in 0 1 2; do python all_axis_branch.py "$f" "$i"; done; done
    LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu ../elliptic/runtime/usr/bin/gp -fq -s 128M all_axis_verify.gp

The branch finder reuses add, neg, div and value from highrank_after6/cubic_radical_sieve.py. The independent verifier has no dependency on that code.
