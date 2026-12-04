# Five polynomial multipliers certify the closed rank-five disk

Let P denote the ordinary rank-five rational numerator for the triangular Wästlund recurrence. Put M=m−5, N=n−5 and
V(M,N,u)=5¹⁰ (mn)⁻⁵ P(m,n,mnu/5). The exact numerator recurrence gives degree at most 10 separately in M,N,u, and V is symmetric in M,N. The five integer multipliers in `rank5-boxes.json` certify V ≠ 0 for every real m,n≥5 and complex |u|≤26/25. The argument only needs triangle inequalities and integer polynomial arithmetic after obtaining V. It applies to the rational numerator after continuation across its denominator poles.

## Coordinate changes

Write T=26, S=25 and v=Su/T. On each listed rectangular patch, take μ=a/b from the certificate, with 0<a<b, and set w=(bv−a)/(b−av). The denominator is nonzero and |w|≤1 since
|b−av|²−|bv−a|²=(b²−a²)(1−|v|²)≥0. Also (b+aw)v=a+bw and b+aw is nonzero. Thus
H(M,N,w)=S¹⁰ (b+aw)¹⁰ V(M,N,(T/S)(a+bw)/(b+aw))
is polynomial. Its prefactor is nonzero on this closed disk.

In a bounded real coordinate M∈[l,h], the coefficient rows are obtained by formally replacing each monomial M^i with the degree-10 polynomial (l+hX)^i(1+X)^(10−i). Row p then receives weight (M−l)^p(h−M)^(10−p). The weighted sum for this monomial equals (h−l)¹⁰ M^i by the binomial theorem. This remains exact at both endpoints. A half-infinite coordinate M≥l uses (l+X)^i with weights (M−l)^p and prefactor one. Use the same constructions independently for N, writing the resulting spectral row polynomials H_pq(w). Each weight is nonnegative, and some weight is positive on every allowed parameter point, including all finite edges. The finite products of the two scale factors are positive.

## Arithmetic witness and nonvanishing

For each patch alone let B(w)=Σ b_j w^j use the listed integers in ascending powers. Write B(w)H_pq(w)=Σ c_j w^j. For each of the 605 coefficient rows the exact verifier checks
c₀ > Σ_{j≥1}|c_j|.
Hence the real part of B(w)H_pq(w) is strictly positive throughout |w|≤1. Multiplying by the two board-coordinate weights and summing shows the real part of the same B times the homogenized numerator is positive. This proves nonvanishing without a separate zero-free certificate for B. The five rectangles and their transposes cover the entire quadrant: split both offsets at 1 inside [0,4]², then cover [0,4]×[4,∞) and [4,∞)². The multipliers have degrees 11,6,6,6,2; their largest coefficient magnitude is 261.

## Reproduction and scope

Run `python verify_rank5_boxes.py` from this directory, or run it by full path. The verifier uses the Python standard library only. It evaluates the original triangular recurrence at 1,331 rational grid points, where all denominator factors are positive. Forward differences independently reconstruct the integer offset table. The rank-five component-degree bound needed for interpolation is the symbolic bound proved in the earlier rank-five numerator package (`rank5_coefficients.py:actual`); the grid alone does not establish the bound. The verifier transforms all three polynomial coordinates by direct multiplication, convolves each row with its patch multiplier and checks all 605 margins. The smallest ratio (c₀−Σ|c_j|)/c₀ exceeds 1/1000 globally. The certificate does not require the discovery LP, numerical roots, a high-order determinant, or strict-interior arguments.

`BOX_RECEIPT.json` records the exact minimum margin fraction and minimizing row of each patch. This is an ordinary exact certificate for the fixed enlarged rank-five radius. It is separate from the sharp-radius proof and the general-rank problem.
