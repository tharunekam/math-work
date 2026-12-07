# Four-rich lines near a bounded-degree curve

Let S be n points in the real plane with at most four on any line. Suppose all but m lie on the zero set of a nonzero polynomial of total degree at most d. For each fixed d,

    t₄(S) ≤ C_d n^(11/6) + m(n−1)/3.

In particular m=o(n) suffices for the small-density conclusion in H2. The bounded-degree case of the four-in-a-line problem is established by Elekes and Szabó, *On Triple Lines and Cubic Curves*, Theorem 4.3. The explicit exponent above follows by applying the collinear-triples theorem of Raz, Sharir and de Zeeuw, Theorem 6.1 in *Polynomials vanishing on Cartesian products: The Elekes–Szabó Theorem revisited*. No originality claim is made.

## Deduction

At most (n−1)/3 four-point lines go through a given point of S. Distinct such lines split their other three points into disjoint sets. Consequently all four-point lines meeting an outlier together contribute at most m(n−1)/3.

For the remaining lines take the distinct irreducible components of the complex projective closure of the curve. There are at most d. A line component contains at most four real points of S. For a nonreal line component its real locus has at most one point, so the bound also applies to it. Real points belonging to an irreducible component not fixed by complex conjugation lie on its distinct conjugate component. Bézout bounds the total number of these real exceptional points by O(d²). The four-point lines through any of the O_d(1) discarded points contribute O_d(n).

Assign every remaining point to one of the nonlinear irreducible components on which it lies. All these components have degree at least two. Consider a four-point line whose points have all survived. If its four labels agree, the common component must have degree at least four by Bézout, since the spanning line is not a component of that irreducible curve. Any triple on the line then has labels whose union of components is neither a line nor a cubic. If two different labels occur, choose a triple containing points with those two labels. Its union of components has degree at least four. Thus every retained four-point line determines a collinear triple of distinct points with a nonexceptional ordered triple of labels.

For a fixed such label triple, the theorem of Raz, Sharir and de Zeeuw gives O_d(n^(11/6)) distinct ordered collinear triples, including when two or three component labels coincide. The exceptions in that theorem are a union equal to a line or a cubic; our choice excludes each. There are at most d³ ordered label triples. Two distinct four-point lines cannot give the same triple. Summing and restoring the discarded points gives the estimate.

## Sources

- György Elekes and Endre Szabó, Theorem 4.3 in the published paper. https://doi.org/10.1007/s00454-023-00556-3
- Orit E. Raz, Micha Sharir and Frank de Zeeuw, Theorem 6.1 in the full journal version. https://arxiv.org/abs/1504.05012
- Aaron Lin, Mehdi Makhul, Hossein Nassajian Mojarrad, Josef Schicho, Konrad Swanepoel and Frank de Zeeuw explicitly state the repeated-component form of that theorem in the proof of Proposition 6.3, including its bound and exceptions. https://www.dk-compmath.jku.at/publications/refereed/2017-02-01/at_download/file#page=23
