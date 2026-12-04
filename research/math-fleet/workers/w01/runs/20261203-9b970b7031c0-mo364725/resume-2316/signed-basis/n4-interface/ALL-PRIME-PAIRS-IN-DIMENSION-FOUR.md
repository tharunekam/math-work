# Every four-dimensional input has a completion over any two prime fields

For any finite integral-acyclic four-dimensional simplicial complex X on m vertices, and any two primes, there is an extension on those vertices with complete three-skeleton and reduced homology zero over both specified prime fields. It contains all original four-simplices and has dimension exactly four. The chosen completion may depend on the primes. The argument below imposes no bound on m. For the pair (2,3) it prescribes the apex of all added four-simplices only when m≤25, by TWENTY-FOUR-VERTEX-INTERFACES.md.

The prior exact-pair theorem in ../PRESCRIBED-APEX-PRIME-PAIRS.md treats all other pairs at every prescribed apex. It remains to treat (2,3). For m≤25 the preceding 24-vertex relative-pair theorem suffices using an arbitrary apex deletion/link chart. For m≥40, ../LARGE-VERTEX-PRIME-PAIRS.md applies directly with n=4. We first supply the missing 26≤m≤39 argument. A second proof below reduces the all-size result to two arithmetic comparisons without needing the 1,771-order calculation.

## The ambient slice and the two ranks it must supply

Use the original ambient four-simplex candidate matrix from ../LARGE-VERTEX-PRIME-PAIRS.md. In detail, let M denote all four-vertex faces missing from X, and P restriction of degree-three chain coordinates (tetrahedra) to M. The columns D=P∂₄ for all ambient four-simplices generate a primitive lattice L. The mandatory columns vanish. Its optional relations are generated integrally by ambient five-simplex boundaries with mandatory coordinates omitted. These claims and the equivalence of optional bases with complexes over each field are proved in the relative integral chart of the cited note; they require no completeness assumption on the lower skeleton.

Color the optional four-simplices red or blue and give mandatory ones color blue. The interface C=P∂₄π_R∂₅ generates the intersection of the two colored column lattices. Put h=rank_Q C. A failed (2,3) matroid-intersection cut would require rank₂ C+rank₃ C<h, by the lattice saturation argument in the cited note. Suppose h>0 and select h independent rows. Averaging their four vertex incidences chooses an old vertex v for which at least αh of these rows avoid v, with α=(m−4)/m. Every column of C is an integral combination of columns indexed by five-simplices containing v, by coning a simplex boundary with v before applying P∂₄π_R. On the selected v-avoiding rows and all v-containing columns, indexed as v*t with t a four-simplex on the other N=m−1 vertices, the entries are

    (c(t)−c(v*R)) ∂₄[R,t],

using the appropriate orientations and the binary color indicator c. Thus the slice is, up to signs, a direct sum of two actual row/column restrictions B of the oriented four-simplex-to-tetrahedron boundary on N vertices. The sum of their rational ranks is at least αh. It suffices to establish for every block B of rational rank t that
\[
 r_2(B)+r_3(B)\ \ge\ t/\alpha.
\]
Indeed ranks of the slice add across the blocks, and each full interface field rank dominates its slice rank. No assertion is made that all the new four-simplices pass through v in this large-vertex argument.

## A determinant estimate inside an actual slice block

Let B be such a block. The audited sharp rank theorem ../SHARP-SIMPLICIAL-RANK.md applied with k=5 gives r₂(B)≥(5/9)t since term rank is at least rational rank. Choose any nonsingular square of order t. Its determinant is divisible by 2^(t−r₂(B))3^(t−r₃(B)), by Smith form and monotonicity of rank under restriction. If r₂(B)+r₃(B)<t/α, then
\[
 {1\over t}\log |\det|^2 >
 2(2-1/\alpha)\log 2+
 2(1+5/9-1/\alpha)\log(3/2).
\]
In fact the total two exponents in the divisibility bound sum to more than (2−1/α)t and the three-exponent is more than (1+5/9−1/α)t. Denote the exponential of the right hand side by
\[
 L(m)=2^{8/9}3^{28/9-2m/(m-4)}.
\]

All four-simplex boundary columns, before restriction, are three-cycles of squared norm five. The orthogonal projector onto three-cycles of the full simplex on N vertices has diagonal β=(N−4)/N, by its binomial(N−1,4) rank and signed vertex symmetry on the binomial(N,4) tetrahedron coordinates. Exterior Cauchy–Schwarz applied to full cycle columns and projected marked coordinate vectors, followed by Hadamard for both Gram determinants, gives
\[
 |\det|^2\le [5\beta]^t,
 \qquad 5\beta=5(m-5)/(m-1).
\]
For every integer 26≤m≤39 one has L(m)>5β. Exact verification raises this inequality to 9(m−4), making its two sides 2^(8(m−4))3^(10m−112) and [5(m−5)/(m−1)]^(9(m−4)). The code verify_dimension_four.py checks all fourteen comparisons by rational arithmetic. This contradicts the hypothetical rank deficit; rank-zero blocks require no estimate. All cuts therefore pass and two-matroid intersection gives the stated common completion.

## A shorter all-size proof using two exact numerical comparisons

When m≤23, apply the prescribed-apex relative-pair argument of TWENTY-FOUR-VERTEX-INTERFACES.md after padding its ground set to N=22. For a failed connected h by h block its lower bound is at least
\[
 9[4(3/2)^{4/7}]^h.
\]
The connected full-column Gram and **diagonal-only** triangle-cycle projector bounds give an upper bound (36/35)[6(19/22)(35/36)]^h. The exact inequalities [6(19/22)(35/36)]^7<4^7(3/2)^4 and 36/35<9 give a contradiction, without a finite scan of block sizes.

When m≥24, choose a nonsingular t by t square of a genuine ambient slice block B and decompose it into connected nonsingular square blocks by its bipartite support. It suffices to prove the desired field rank sum bound for each connected square D of order b, since the square's field ranks are at most those of B. For b=1,2 its determinant is a unit: distinct four-simplices have at most one common tetrahedron, so a 2-by-2 determinant has at most one nonzero monomial. Both field ranks equal b and 2≥1/α. For b≥3, apply the same sharp binary-rank and Smith lower bound to D itself, with b replacing t.

In full coordinates two distinct four-simplex boundaries whose selected columns share a nonzero row have inner product ±1; distinct four-simplices cannot share a second tetrahedron. As D is connected, order its columns along a growing overlap tree. The first column has squared norm five. Each subsequent squared distance to the earlier span is at most 5−1/5. Thus the full column Gram determinant is at most 5^b(24/25)^(b−1). Applying the same cycle projector on the rows gives
\[
 |\det D|^{2/b}\le5\beta(24/25)^{(b-1)/b}
 \le 5\beta(24/25)^{2/3}.
\]
At m=24 one has L(m)>5β(24/25)^(2/3), checked exactly by raising to 9(m−4)=180. The ratio L(m)/(5β) increases for real m≥6. Its logarithmic derivative is
\[
 \frac{8\log3}{(m-4)^2}-\frac4{(m-5)(m-1)}>0
\]
because log 3>1 and 2(m−5)(m−1)−(m−4)²=m²−4m−6>0 there. Hence a failed connected block would contradict the determinant bound for every m≥24. This closes the global (2,3) cut in all vertex counts without using the large-m threshold separately.

These are ordinary mathematical arguments. The full integral extension, and arbitrary prescribed-apex (2,3) completion for m>25, are separate questions.
