# A cubic-field descent on a rank-eleven transverse gap

Take the first two positive difference pairs in the ordinary rank-eleven list in fermat-full.md. Their perpendicular Fermat twist has cube-free gap

    D = 12926015307133035361168673511566270948662138660751.

The rational and Eisenstein isogeny Selmer computations give an upper bound of five. Two independent Fermat points are immediate from the left and right columns. Their Eisenstein classes generate a plane with first coordinate zero. A class outside that plane has representative (1,0,0,0,2,0,0,1,0), with M=204410303641, a=197864, b=517319 and K=3D/M. Its auxiliary binary cubic is

    F(X,Y) = b(X³+Y³) + 3(a−b)X²Y − 3aXY² = KZ³.

The covering function in global2/third_gap_complex_verify.py reconstructs a Fermat point from a rational solution and checks its Weierstrass equation. Every nonzero affine solution on this previously missing class gives a third direction alongside the visible two by their independent descent classes.

## Norm and compact generators

Let θ be a root of F(t,1). The cyclic cubic field has discriminant 3384469351003071246407361. Its reduced polynomial and the expression for θ are in perp_nine_field.log. PARI computes class-group structure [3,3] and regulator approximately 25,741,752,116. The constructions use explicit principal ideal relations. The finite searches make no assumption that a conditional class-group calculation certifies every global lift.

The norm identity is N(b(X−θY))=b²F(X,Y). The normalized ideal (b,bθ) has norm b². The seven primes dividing K apart from 3 split in the field. For each prime choose one of its three primes above it, and include the unique prime above three. The resulting target ideal J has norm b²K. Its baseline choice and every change by switching a split prime ideal have explicit principal generators. Include the two fundamental units reported by PARI and principal generators of the cubes of its two class-group generator ideals. This gives nineteen elements including the baseline.

To keep arithmetic small, replace each exponent in a compact PARI principal or unit factorization by its congruent exponent −1,0,1 modulo three. The new field element δ differs by a field cube. The exact ideal (J/(δ)) has exponents divisible by three for the associated J, and its cube root gives the corresponding fractional lattice for γ. The equation on γ is

    δγ³ ∈ span_Q(1,θ).

Writing δγ³ = b(X−θY) gives the binary root; the third coordinate is N(γ)·∛(N(δ)/(b²K)). The code verifies this rational cube condition. Multiplication by the cube-generators for either ideal class changes the lattice target by a cube ideal. Over the splitting field the three coordinates of δγ³ are the cubes of independent linear forms, scaled by nonzero constants. They cannot vanish together at a projective point. The pullback of a binary plane line has degree nine on the ternary curve, giving the degree-three map to the binary isogeny cover when smooth. For each of the 729 retained ternary cubics, PARI computes a Jacobian with c₄=0 and c₆ ratio to the ordinary D twist an exact rational sixth power. The binary cover has the weighted D twist as its Jacobian. Thus each composite degree-nine map induces multiplication by ±3 after rational identifications, since the ordinary j=0 curve has rational endomorphism ring Z. The norm identity supplies the exact test for candidate points. Run perp_nine_jacobian.gp after generating perp_nine_global_data.gp to verify all 729 comparisons.

## Residues and rational-coordinate search

There are 3⁷ choices of split primes and 3⁴ choices of units and ideal classes. At a split prime p the residues of θ are three distinct roots r_j. If the selected reduction is r_j=X/Y, the ratio of b(X−r_mY) and b(X−r_nY) for the other two indices is (r_j−r_m)/(r_j−r_n). After division by their powers of the rational prime p, the angular components of the two corresponding δ embeddings must give the same cubic character for this ratio. The factors from γ are cubes. Seven such tests leave 729 of the 177,147 candidate presentations. The count does not identify isomorphic covering curves. A further unit-group computation modulo the seventh power of the ramified prime over three retains all 729.

For each surviving δ the program constructs the integral ternary form on its fractional lattice by taking the coefficient perpendicular to span(1,θ) in δγ³. Lattice reduction is weighted at the three real embeddings by the absolute cube roots of the embeddings of δ. The transformed basis is checked for determinant ±1. Local gradient spans force linear restrictions on primitive coordinates. Each surviving form has six additional prime reductions splitting into three lines. Intersecting those choices and reducing the lattice gives 3⁶=729 charts per form, for a total of 531,441 charts.

Every signed projective integer triple of maximum absolute coordinate at most 13 in each chart was tested by evaluating the primitive cubic modulo 2⁶⁴. Negation allows the final nonzero coordinate to be positive. There were 5,223,002,148 evaluations in the inner loops, plus the separate projective point (1,0,0) in each chart. No congruence hit occurred. The exact rational control uses the same cubic field, the artificial right-hand side F(2,1)=−364773 and the point (2,1,1). It passes the ternary congruence search and the norm lift back to (2,1,1).

The cube-square problem and the global solvability of these 729 covers remain open. Reproduce the field, forms, split charts, control and search with python perp_nine_replay.py in this directory. The script compares the stage-by-stage exact receipts in a clean temporary directory.
