# Diameter-path phase locking without projected packing

2026-12-08 UTC; w57, generation 2. Written mathematics only, not Lean-verified or independently reviewed. Inputs: EXACT-TWO-PHASE-FLEX.md and INDEPENDENT-PHASE-LOCKING.md. This is a sufficient condition for excluding the special two-rate weak velocity on a selected contact-minimal optimizer. It does not assert that the condition holds in every original optimizer.

## 1. Two diameter chords have a short Euclidean endpoint matching

Let ab and cd be any two distinct unordered diameter pairs of a planar placement of diameter D>0. We allow shared endpoints. Orient the pairs arbitrarily, put d1=b-a, d2=d-c, u=(d1+d2)/2, w=(d1-d2)/2, and m=(c+d-a-b)/2. Then u dot w=0, |u|^2+|w|^2=D^2, and the two endpoint matchings have displacement lengths |m+u|,|m-u| and |m+w|,|m-w|, respectively (up to signs). All four distances are at most D. Write a0=max(|u|,|w|), b0=min(|u|,|w|), r=|m|. The maximum squared distance in either pair gives
    r^2 + 2|m dot u| <= |w|^2,
    r^2 + 2|m dot w| <= |u|^2.
In particular r<=b0. Adding the inequalities and using orthogonality in the plane gives
    r^2 + b0 r <= D^2/2.
Indeed if b0>0 the two normalized directions form an orthonormal basis, so |m dot u|+|m dot w| >= b0 r. If b0=0 then r=0 directly. Since b0>=r we also have r^2<=D^2/4.

Now b0^2+r^2<=7D^2/10: if b0^2<=9D^2/20 this follows from r^2<=D^2/4; otherwise r^2> D^2/5 would give b0 r>3D^2/10 and violate r^2+b0 r<=D^2/2. In the latter case use b0^2<=D^2/2.

Choose the matching corresponding to the smaller of u,w. By Cauchy-Schwarz its total Euclidean length is at most
    sqrt(2*(|m+z|^2+|m-z|^2)) = 2 sqrt(r^2+b0^2) <= sqrt(14/5) D,
where z is that smaller vector. This is strictly better than sqrt(3) D and allows a fixed slack above the triangular-lattice path stretch 2/sqrt(3). No separation, planarity of a graph, optimality, or diameter-vector uniqueness is used in this matching lemma; the ambient dimension two is used in the orthonormal-basis inequality.

## 2. Closed-walk locking of additive phases

Assume D>1 and a finite one-separated placement X has an exact two-phase additive splitting x=A_x+B_x, where every active unit or diameter edge has either zero B increment (color A) or zero A increment (color B). Each active edge has exactly one color. Along any closed walk of active edges, the sum of signed original edge vectors of each color is zero, by telescoping the corresponding coordinate. Repeated edges in the walk count with multiplicity.

If a closed walk uses exactly two diameter edge traversals, from distinct unordered pairs, and k unit edge traversals, and the two diameter rows have different colors, each color's unit vectors must sum to the negative of its own diameter vector. The triangle inequality requires at least ceil(D) unit traversals in each color. Thus k>=2 ceil(D). In particular if k<2D the two diameter rows are the same color. This includes two diameter chords sharing an endpoint and a unit path between their other endpoints, or disjoint chords joined by two unit paths in either endpoint matching. The unit paths may overlap or repeat vertices, since the argument is a telescoping identity and not a simple-cycle argument.

For a closed walk with one diameter traversal and k unit traversals, its diameter color requires at least ceil(D) units. If the other color appears at all it needs at least two unit traversals to sum to zero. Hence if k<ceil(D)+2 all rows have the diameter color. In particular a shortest unit path of length at most ceil(D)+1 between diameter endpoints is locked to that chord. This uses no additional assumptions on the projected coordinate point sets.

An independent local lock is that a simple five-cycle of unit contacts in an original triangle-free one-separated placement is monochromatic. Otherwise each color appears at least twice, so the split is 2+3. The three unit vectors of the latter color sum to zero, hence the sum of any two of them is the negative of the third and has length one. Among three edges on a five-cycle two are cyclically consecutive. Their three original vertices form a unit equilateral triangle, contradiction. For a mixed four-cycle, the split must be 2+2, each color pair consists of opposite vectors; a simple cycle cannot place those opposite traversals consecutively (it would revisit a vertex). Thus opposite edges are always the same color, whether the four-cycle is mixed or monochromatic.

These are finite combinatorial propagation rules on active rows. Form equivalence classes by joining opposite rows of a simple unit four-cycle, all rows of a triangle-free unit five-cycle, all rows of a diameter-plus-short-unit-path walk as above, and the two diameter rows of any two-diameter walk with fewer than 2 ceil(D) unit traversals. Every exact two-phase splitting must be constant on each class.

## 3. A conditional no-two-rate theorem from terminal graph stretch

Let d_U(x,y) be shortest unit-contact-walk length, with infinity for disconnected pairs and zero for coincident sites. Suppose that for every pair of original diameter endpoints
    d_U(x,y) <= s |x-y| + e
where e>=0 and s>=0 satisfy
    s sqrt(14/5) D + 2e < 2D.
For any two distinct diameter rows, the Euclidean matching in Section 1 has two connecting paths whose total integer length is less than 2D. The closed-walk lock from Section 2 applies, so every diameter row has the same phase color.

In particular the condition holds for s=2/sqrt(3), e=o(D) as D tends to infinity, since sqrt(56/15)<2. It also holds with e=0 and any s<sqrt(10/7). Only distances between original diameter endpoints are required, not all sites. A weaker sufficient condition is connectivity of the graph on unordered diameter rows in which two rows are adjacent when either endpoint matching admits two unit walks of total length less than 2 ceil(D).

Now suppose at fixed n a triangle-free global optimizer exists, and choose one minimizing the total count of active unit and diameter rows among triangle-free global optimizers. For a weak velocity with neutral diameter rates having distinct endpoints l<h and no neutral unit rate strictly between them, EXACT-TWO-PHASE-FLEX.md shows that on this selected optimizer all old active rows must be neutral endpoint-rate rows, and the exact additive splitting realizes their two colors. Both colors occur on diameter rows by definition of l,h. The conclusion above contradicts this. Alternatively, for any exact two-phase splitting on this selected optimizer with both colors nonempty among the active rows, if all diameter rows have color A then color B has only unit rows. Dilating all B coordinates by 1+eta preserves phase A rows, increases phase B unit lengths, and preserves every inactive inequality for sufficiently small eta>0. It gives a same-cardinality triangle-free optimizer with fewer active rows (or a strict improvement if the diameter drops), impossible. Therefore no nontrivial two-phase splitting on active rows can coexist with the terminal stretch or the weaker locking connectivity.

## 4. Scope and remaining obligations

The endpoint-matching lemma, two-diameter walk lock, and five-cycle lock are independent written results. They avoid the extra projected separation and triangle-free hypotheses in the phase-quotient count. The terminal stretch requirement is on the original exact unit graph, not a near-unit graph. It has not been established from the near-triangle packing theorem, rhombic patches, or global optimality; a nearly triangular lattice geometry with only two exact contact directions need not have triangular-lattice graph stretch. Nor has a weak velocity with the required rates been constructed for arbitrary triangle-free global optimizers. The finite lock conditions only exclude the endpoint-rate obstruction under explicit additional hypotheses; they do not show an exact unit triangle in the original optimizer or settle the arithmetic matching. No official proof submission or native verification is claimed.
