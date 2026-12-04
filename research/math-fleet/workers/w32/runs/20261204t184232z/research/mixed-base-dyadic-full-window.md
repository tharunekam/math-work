# A positive dyadic construction over a base with complex places

Consider a quadratic \(K/F\) with a physical real place of \(F\) becoming complex and with the usual Minkowski embedding of \(O_K\). Write \(P_{\rm opt}\) for the product of unit disk, real diamond, and complex \(\ell^1\)-ball extremizers specified in companion blob 85cff22698fa9725ed31b4597cf7f354b17f4901. Here both colors will fill the entire regular archimedean window. Two choices of finite congruence conditions make them disjoint and improve the explicit construction coefficient.

Write \(d=[F:\mathbb Q]\) and \(\mathcal E\) for the fixed-field coefficient in (4) of that companion. Suppose \(F\) has either a ramified dyadic prime of any residue degree, or a norm-two prime which splits in \(K\). There are disjoint balanced planar sets of every sufficiently large size \(n\) satisfying
\[
 \limsup_{n\to\infty}\frac{|\Delta(A_n,B_n)|\sqrt{\log n}}n\le\mathcal E.
 \tag{1}
\]
The source product has the same geometry as the full half-window construction whose coefficient was \(2\mathcal E\). The improvement comes from holding opposite congruence conditions on the two colors at the dyadic prime. It does not require \(F\) to be totally real.

## Local restrictions and cardinality

If \(\mathfrak p O_K=\mathfrak P^2\) ramifies above two, write \(O_K/\mathfrak P=O_F/\mathfrak p=\mathbb F_q\) with \(q=2^f\). Color \(x\in O_K\cap TP_{\rm opt}\) by the field trace of its residue to \(\mathbb F_2\). The trace is a nonzero linear functional by separability, so both colors have half the ambient lattice-point density. A cross difference has residue \(u\) of trace one. Its norm has residue \(u^2\), since the quadratic involution acts trivially on the residue field. Thus the norm residue also has trace one. For \(q=2\) these conditions are simply the two cosets of \(\mathfrak P\) and a \(\mathfrak p\)-unit norm.

If \(\mathfrak p O_K=\mathfrak P\mathfrak P'\) splits, use
\(O_K/\mathfrak p O_K=\mathbb F_2\times\mathbb F_2\). Color a point by the sum of its two residue coordinates. Each color has two of the four residues and half the ambient density. A cross difference has residue \((1,0)\) or \((0,1)\), hence its norm is divisible by \(\mathfrak p\). In either case the physical embedding distinguishes all lattice points, and in particular the planar sets are disjoint.

## The factor one half

At a split or ramified norm-two prime, the unconstrained local Euler factor for **ideal** norms is \((1-2^{-z})^{-1}\): valuation \(j\ge0\) can occur for every \(j\), counted once for the output ideal. At the ramified prime keep exactly valuation zero; at the split prime keep exactly positive valuations. In the unweighted ideal count these replace the factor at \(z=1\) by one half its old value. To see that the generator and finite-class selection do not undo this factor, apply the same finite-class and archimedean shape character expansion as for the unrestricted coefficient. In a character component the specified-prime factor is a geometric series with ratio \(\chi(\mathfrak p)2^{-z}\) on the ideal norm group, since \(\mathfrak p\) itself belongs to that group. The local multipliers are respectively \(1-\chi(\mathfrak p)2^{-z}\) and \(\chi(\mathfrak p)2^{-z}\). These are analytic at \(1\) for fixed character. The only leading component is the trivial one and its multiplier equals \(1/2\). All fixed nonleading twists retain the same lower order. The finite-place coupons for integral realization may exclude \(\mathfrak p\); removing one prime from a positive-density coupon set leaves the saturation argument unchanged. For an upper bound one can also count all locally eligible generators of norm-compatible ideals.

For a ramified dyadic prime of residue size \(q>2\), the valuation-zero factor is \(1-1/q\) and the further residue condition retains \(q/2\) of the \(q-1\) nonzero residues. Indeed the local norm-unit residue map \(u\mapsto u^2\) is bijective in characteristic two. Conditional on valuation zero, these residues are uniformly distributed by the joint finite ray/archimedean shape theorem in companion b38ab2db63e923b703afd819d74470d90469ee60, §2. Equivalently the same fixed-conductor Hecke expansion there treats the local norm-unit residue characters, with weak approximation excluding pure norm powers for every nontrivial residue character. The product \((1-1/q)(q/2)/(q-1)\) again equals \(1/2\).

It follows that the count of actual integral norm elements in the full relative norm image of \(TP_{\rm opt}-TP_{\rm opt}\), with the requisite \(\mathfrak p\)-condition, is asymptotic to one half its unrestricted value. These product windows have Jordan-measurable images. Therefore
\[
 |\Delta(A_T,B_T)|\ \le\
 (1/2+o(1))\,L_{K/F}|\mathcal Q(P_{\rm opt}-P_{\rm opt})|
 \frac{T^{2d}}{\sqrt{\log(T^{2d})}}.
\]
Each color size is asymptotic to \(\tfrac12|P_{\rm opt}|T^{2d}/\operatorname{covol}(O_K)\). Choosing the smaller count and trimming the other color preserves the upper bound. For an explicit all-size choice take the smallest positive integer \(T\) for which both colors contain at least \(n\) points. Counts in consecutive integer dilations have ratio tending to one in either color, from the fixed-lattice asymptotic and nestedness. Trim both arbitrarily to \(n\) points. This proves (1).

In the ramified case all integral representatives of an eligible norm have residue of trace one, by bijectivity of squaring in \(\mathbb F_q\). The orientation density argument of the companion realizes, up to a negligible exception, every norm in each compact interior portion of the target, with the required archimedean margins. Given such a difference \(w\), round an admissible first endpoint to the full-rank additive sublattice of trace-zero residue classes. The other endpoint equals the first minus \(w\) and lies in the opposite coset. Thus the untrimmed regular masks in the ramified case have the indicated actual leading constant. Formula (1) only uses their upper count and makes no assumption on which values survive arbitrary trimming.

## A mixed-base example

Let \(F=\mathbb Q(\theta)\), where \(\theta\) is the real zero of \(x^3+x^2+x+2\). The polynomial has no rational root and its derivative is positive, giving signature \((1,1)\). Its discriminant is \(-83\), squarefree, so \(O_F=\mathbb Z[\theta]\). Modulo two the polynomial is the squarefree product \(x(x^2+x+1)\). In particular \(F\) has a degree-one dyadic prime whose completion is \(\mathbb Q_2\). Take \(K=F(i)\). This is quadratic since \(F\) has a real place, which becomes complex. The chosen dyadic completion ramifies in \(\mathbb Q_2(i)\). The two-color construction above therefore applies with one genuine split complex auxiliary place, and all sufficiently large cardinalities have explicit complete-window lattice witnesses after trimming.

This is an ordinary fixed-field construction. The factor-two gain supplies no degree-uniform vanishing of \(\mathcal E\), and the growing-family lower bound for \(\mathcal E\) in the companion still applies under its stated residue hypotheses.