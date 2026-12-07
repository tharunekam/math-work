# Every missing site permits retention of three twentieths of an infinite B₃ row

For every infinite integer B₃ set A⊂N and every n∉A there is a B₃ set X containing n with
```
liminf_N |X∩{a₁,…,a_N}|/N ≥ 3/20 .
```
Consequently the optimal possible universal threshold in the robust-containment problem for B₃ rows lies between 3/20 and 1/2, using [GreedyHalfOverlapAllOrders.md](GreedyHalfOverlapAllOrders.md) for the other direction. The single-arc 1/7 guarantee in [FareySingleInsertionRetention.md](FareySingleInsertionRetention.md) gave an actual limit. Here the lower limiting bound improves by 1/140; the selection includes an additional deletion step.

Remove the finitely many a≤n and translate by −n so the target is zero and all remaining sites are positive. For almost every real θ the sites with xθ mod 1 in I=(2/5,3/5) have asymptotic relative rank density w=1/5 by metric Weyl equidistribution. Inserting zero in a retained set requires excluding equal subsums of distinct positive lengths ≤3. Positivity handles empty sums, and 3I and 2I are disjoint modulo one. There is at most one equation a+b=d in the old B₃ row: two primitive representations of zero by a+b−d would give a+b+d'=a'+b'+d, and d>a,b forces d=d'. Delete one involved site if necessary. Only the comparisons a+b+c=d remain.

## The disjoint input triples

Each output d supports at most one unordered triple by B₃. Moreover the sets of input sites of distinct such triples are disjoint. If a common input a occurred in distinct triples, b+c+d'=b'+c'+d. Since d=a+b+c>b,c, B₃ forces d=d', and the input triples then agree. In each prefix of N old sites, count those equations with output in the prefix (their positive inputs are earlier). The u unary edges, with three equal inputs and d=3x, form disjoint chains along multiplication by 3. Let t be the number of nonempty chains. Then t≤N−u. Each remaining edge uses at least two distinct inputs outside the u unary input sites, so its count e obeys 2e≤N−u.

Start from the arc-selected sites. Within each unary chain keep alternating vertices of each consecutive selected run, starting with its smallest. This online rule agrees with restriction to prefixes. For a chain of L edges, the number removed is the alternating sum, over k=1,…,L, of the number of length-k edge strings whose k+1 vertices are all selected, with first sign positive. On an active run of l edges this is l−(l−1)+…=ceil(l/2), as required. For a k-edge string starting at x, all its phases lie in I precisely on an interval of length w/3^k in xθ. Indeed the points stay about 1/2 and multiplication by 3 has only its central branch returning to I from I. For fixed k the starting sites of such strings, ordered by their final sites, are distinct integers. Metric Weyl gives their arc count as w/3^k times their number plus o(N), valid for all prefixes. The even and odd truncations of the alternating sum bracket the exact value; their expected gap is at most Nw/3^k and their actual gap has that same upper bound up to o(N) for any fixed k. Let k tend to infinity after N. Thus total unary deletions agree up to o(N) with the sum over prefix chains of
```
w Σ_{k=1}^L (−1)^(k−1)(L−k+1)/3^k
  = w [L/4 + (1−(−1/3)^L)/16] ≤ L/20+1/60 .
```
This gives a cost at most u/20+t/60+o(N).

## A metric estimate for nonunary inputs and outputs

Take the list (x_i,d_i) consisting of the smallest input and output of each nonunary equation, in order of the output. Both coordinates are injective and x_i<d_i. For every primitive integer direction (p,q) with max(|p|,|q|)≤2, every affine line in this direction meets the list in O(1) points. Horizontal and vertical lines use coordinate injectivity. Up to signs the other normals are (1,1),(2,1),(1,2), with arbitrary relative sign; the corresponding level sets have bounded multiplicity by B₂ or B₃. For example 2x−d=2x'−d' gives 2x+d'=2x'+d, forcing x=x',d=d'. For a positive pair sum the order x<d rules out reversal. The signed pair differences are nonzero.

We establish for almost every θ that at most (1/15+o(1))m of the first m records have both x_iθ and d_iθ in I. The following detailed Fourier argument permits arbitrary clustering of the integer records on other rational affine lines.

Fix a finite complex trigonometric polynomial P on the two-torus majorizing the box indicator; take P real with P≥0. For a geometric prefix m_j=floor((1+ε)^j) identify all affine integer lines which are levels of one of its finitely many nonzero Fourier frequencies and contain at least m_j/j² of the records. There are O_P(j²) such lines. Assign records on their union disjointly to the first such line in any fixed order. On the remainder the squared L² norm in θ of each nonzero Fourier sum divided by m_j is at most 1/j²: group the frequencies kx_i+l d_i by equal integer value, use their multiplicities ≤m_j/j², and use orthogonality. Hence the normalized remainder contributes its relative size times the torus mean of P plus o(1) almost surely, by Borel–Cantelli.

On each assigned line write records as v₀+s_i(p,q) with distinct integers s_i and a primitive direction. Replace the sample value of P by its Haar mean along the translated circle θv₀+(p,q)R/Z. For each fixed Fourier mode, constant modes along this circle agree exactly; the squared L² norm of the unnormalized error from any line of m' assigned points for a nonconstant mode is m', by orthogonality of its distinct s_i frequencies. By Cauchy–Schwarz over at most O_P(j²) lines the squared L² norm of their total error divided by m_j is O_P(j²/m_j). These errors are also summable over j. The line translations may depend on θ: their common phase factors have absolute value one in this bound.

For all large j every heavy line has primitive direction with max(|p|,|q|)≥3, by the bounded multiplicities above. On every translated circle with such a direction and both coordinates nonzero, the box I×I has Haar mass ≤1/15. In fact conditioning on the coordinate of maximal absolute slope b, the other coordinate runs through b equally spaced values, by coprimality. At most ceil(b/5) lie in I, and ceil(b/5)/b≤1/3 for every b≥3. The conditioning coordinate costs a further factor 1/5. The two-torus mean of the box is 1/25.

To pass rigorously from P to the indicator, choose continuous univariate majorants equal to 1 on the closed arc and supported within its η-enlargement, with values in [0,1]. Uniformly approximate them from above by trigonometric polynomials, and take the product. Every eligible circle projects to uniform measure on each individual coordinate, so the total boundary errors are O(η) uniformly over *all* translations and slopes. The same holds on the full torus. First send the uniform approximation and η to zero along countable choices. Interpolate from the geometric prefixes since the counts are monotone, and send ε to zero. This proves the claimed upper frequency 1/15. A finite list has negligible effect.

Delete the output of every nonunary equation whose smallest input and output both passed the original arc test. In every N-prefix this costs at most e/15+o(N), and it removes every surviving nonunary violation. Together with the unary budget and the possible single finite deletion the total cost is at most
```
u/20+t/60+e/15+o(N)
 ≤ u/20+(N−u)/60+(N−u)/30+o(N)
 = N/20+o(N).
```
Starting from N/5+o(N) sites proves the asserted 3/20 lower relative density. All metric full-measure sets used in the choices were countable intersections. The original target n is restored by translating back.
