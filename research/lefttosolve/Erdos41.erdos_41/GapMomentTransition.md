# Almost all rank gaps are small while almost all shell length lies in large gaps

Let a₁<a₂<⋯ enumerate any integer B₃ row, let m=2^j, and write g_i=a_(i+1)−a_i and U_i=g_i/m² on m/2≤i<m. The estimates also apply to a finite row on any band of complete shells that it contains. A density-zero assertion below means upper Banach density zero in the dyadic exponent j: the maximal exceptional proportion in any band of K consecutive exponents tends to zero with K. Statements for uniformly bounded finite cubic deadlines are uniform over the finite rows.

## A separated subset of actual entries

For any fixed D,η,σ>0, the exponents with at least σm indices satisfying

    m/2≤i<m,       a_i≤D m³,       g_i≥η m²

have upper Banach density zero. If the row starts at zero, translation by one gives positive integers and only enlarges D by an absolute additive constant.

Indeed, the left endpoints a_i of the selected gaps are actual B₃ row entries. For i<i' among them, a_(i')−a_i≥g_i≥ηm². In the normalized coordinate x/m³ they are spaced by at least η/m. Any bin of width w therefore contains at most 1+wm/η of them. For their empirical measure normalized by 1/m, the histogram height is at most 1/(mw)+1/η. For any requested finite resolution J and for all m≥2^J, this is at most 1+1/η at every dyadic width 2^(−l), 0≤l≤J. Thus every indicated shell is a contact to the exact parameters of EffectiveSparseContacts.md, after discarding at most J early exponents. That uniform finite contact bound proves the assertion. Its counting argument only needs the contact entries in the given finite band. Alternatively, a finite B₃ row can be continued by repeatedly adjoining one integer greater than three times its last entry.

## Consequences at a bounded cumulative cubic deadline

Assume a_i≤D i³ throughout the shells considered. Use the uniform probability on their m/2 gap indices and write E_j for the average on shell j. For every fixed η,ε>0 the exponents with Pr_j(U_i≥η)≥ε have upper Banach density zero. Also

    1/72 ≤ E_j U_i = 2(a_m−a_(m/2))/m³ ≤ 2D

at every shell m≥4, since m/2+1 consecutive B₃ entries have diameter at least (m/2)³/18. The following limits are in upper Banach-density sense, so for each fixed error threshold the exponents violating the indicated limit have upper Banach density zero.

1. For each fixed G>0, E_j min(U_i,G) tends to zero. For any η>0 it is at most η+G Pr_j(U_i≥η). These bounded truncated means also tend to zero in moving-band average.
2. For each δ,ε>0, outside a density-zero set of exponents, the largest ceil(δm/2) gaps account for at least a 1−ε share of the shell diameter. Choose G>2D/δ, so that at most a δ fraction of the gaps have U_i>G. The total length in the others, divided by the shell diameter, is at most 72 E_j min(U_i,G).
3. For 0<p<1 the shell moment E_j U_i^p tends to zero. For thresholds 0<η<G, split the expectation into small, middle and large U_i to get η^p+G^p Pr_j(U_i≥η)+2D G^(p−1). First take η small and G large; the middle term then tends to zero. For every p>1 the moment E_j U_i^p tends to infinity. In fact E_j U_i^p ≥ G^(p−1)(E_j U_i−E_j min(U_i,G)). Choose fixed G arbitrarily large and use (1). More generally, for any nonnegative function Φ with Φ(t)/t→∞ as t→∞, E_j Φ(U_i) tends to infinity by the same estimate with inf_(t>G) Φ(t)/t in place of G^(p−1).
4. Sampling a rank uniformly in the shell gives U_i tending to zero in probability in this density sense. Sampling an integer uniformly in [a_(m/2),a_m) gives the containing gap U_i tending to infinity in probability: the value-sampled probability of U_i≤G is the total length of these gaps divided by the shell diameter, at most 72 E_j min(U_i,G).

The transition at p=1 describes any putative infinite cubic-density B₃ enumeration, and it constrains increasing families of finite rows even without assuming they are parts of one infinite enumeration.
