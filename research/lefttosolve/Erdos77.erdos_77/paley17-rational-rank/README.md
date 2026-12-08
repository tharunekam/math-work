# Prescribed Paley adjacency has fitting rank 13 over the rationals and the 3-adics

On vertices ℤ/17 let A_ij=1 if j−i is a nonzero square and 0 otherwise. Over a field F, minimize rank(A+diag d) over all 17 independently chosen elements of F. The exact minimum is **13 over ℚ and over ℚ₃**. Over ℝ the previously established minimum is nine. The difference occurs on the actual 17-vertex (4,4)-critical Ramsey graph. The off-diagonal edge weights are prescribed to equal one. This choice matters when comparing the result with graph minimum-rank conventions which allow arbitrary nonzero edge weights.

There is one ordinary integer witness, with coordinates in vertex order 0,…,16:
$$d=(-2,-4,-2,0,-4,0,0,0,-2,-2,0,0,0,-4,0,-2,-4).$$
Its exact rational kernel has dimension four. The last four coordinates of the listed kernel vectors have diagonal coefficients −1,−1,−2,−1. Direct row elimination and multiplication verify every vector in [the certificate](projective-census.json). The [Lean source](RamseyPaleyRational.lean) supplies a 17×13 times 13×17 rational factorization and the inverse of the top 13×13 principal block. Both have small denominators. The exact stock checker invocation and source digest are pinned in this packet. The lower bound against every possible rational or 3-adic diagonal uses the finite projective computation below.

The original [W16 fixed-diagonal work](https://github.com/tharunekam/math-work/tree/13ff375d26709ba8ee92c6c9354f9c6a834b3829/research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/induced-rank-edits) gave the real rank nine by an explicit quadratic factorization, and found the base-field minimum 13 over F₃ by enumerating 3¹⁷ finite diagonals. The [integral precision calculation](https://github.com/tharunekam/math-work/pull/515) counts the optimal diagonals modulo 3^h. These earlier finite-residue conclusions alone do not bound rational diagonals whose denominators are divisible by three. The following argument includes those diagonals.

## Reducing arbitrary denominators

Let T index the nonintegral 3-adic diagonals and F its complement. For i∈T use the reciprocal parameter e_i=1/d_i∈3ℤ₃. Write E=diag(e_i). The T block factors as E⁻¹(I+EA_TT), whose second factor is a unit matrix modulo three. Eliminating it leaves a symmetric block on F,
$$H=A_{FF}+\operatorname{diag}(d_F)-A_{FT}(I+EA_{TT})^{-1}EA_{TF}.$$
Rank over ℚ₃ is |T|+rank(H). Reducing H modulo three gives the ordinary fixed-adjacency completion on the finite vertices. A proposed rank at most 12 on 17 vertices requires nullity at least five in this reduction. Each projective chart assigns each vertex one symbol in {0,1,2,∞}. The first three specify d_i mod3, the last specifies e_i=0 mod3.

There are 4¹⁷=17,179,869,184 charts. The exhaustive pivot recursion below retains exactly 1,224 with nullity at least five. Direct ordinary elimination confirms that the nullity of each is exactly five. For 612 charts, four coordinates are infinite, and for 612 charts, five are infinite. Together they comprise ten orbits under the 136 affine automorphisms. Complete integer representatives, principal pivots and dual witnesses are in [the receipt](projective-census.json).

## An obstruction at modulus nine

Set e=0 and lift the finite entries to 0,1,2 as integers. Choose a unit principal minor P of the finite matrix of size |F|−5. Let S denote its symmetric 5×5 Schur complement. It vanishes modulo three. In the chart reduced modulo three let the columns of K form the kernel basis equal to the identity on the five free coordinates.

For a first finite diagonal digit t_i, the change in S/3 modulo three is t_i k_i k_iᵀ, where k_i is the transpose of row i of K. For i∈T put e_i=3t_i mod9 and w_i=(A_iF K)ᵀ. Its contribution is −t_i w_i w_iᵀ. Indeed (I+EA_TT)⁻¹E equals E modulo nine and the derivative of a Schur complement at the rank stratum restricts the variation to K. More explicitly, if C₁₂=B is the off-pivot block, then K has upper block −P⁻¹B and lower block I. Expanding the inverse of the perturbed P to first order gives precisely KᵀδH K. The 3-adic rank hypothesis requires the Schur complement to vanish over ℚ₃, hence in ℤ₃ and modulo nine.

The 15 upper triangular entries give a 15×17 system in t. On every one of the 1,224 charts its coefficient rank is 14, whereas adjoining S/3 increases rank to 15. Each row of the orbit receipt gives a linear functional annihilating all 17 columns but not the target. Thus no projective point with the necessary nullity can lift even one digit. This excludes all rank-at-most-twelve matrices over ℚ₃, including those with arbitrarily negative diagonal valuations. The integer witness gives equality. Embedding ℚ into ℚ₃ and using the same witness proves the rational result.

The same integer witness bounds fitting rank by 13 at every modulus. At each modulus divisible by three, reduction modulo three forces at least 13 by the earlier finite census. Therefore **all such moduli have exact fitting rank 13**, even if they also have large prime divisors. Over the reals and the quadratic field ℚ(√17), the previous symmetric quadratic-root construction attains nine. In particular extension of scalars from ℚ to ℝ changes this prescribed minimum rank on a genuine Ramsey-critical graph.

## Finite enumeration with projective pivots

For a symmetric zero-diagonal ternary matrix M represent a chart by subspaces of the coordinates (x_i,y_i) in the graph y=Mx. The three finite lines impose y_i=−d_i x_i and the infinite line imposes x_i=0. The dimension of their simultaneous intersection equals the nullity of the finite principal completion. In each recursive call choose the first vertex v and write a_i=M_vi.

* With d_v=∞ delete v.
* With d_v=b∈{1,2}, eliminate v; off-diagonal entries become M_ij−a_i a_j/b. Remove the induced diagonal by translating every remaining finite digit. The two possible reciprocals in F₃ equal b.
* With d_v=0 and v isolated, v contributes one free dimension. If u is a neighbor, simultaneously change coordinates (x_i,y_i)↦(y_i,−x_i) at u and v. The 2×2 principal block on v,u is invertible and the v line becomes infinite. Delete v. Put a=M_vu. On the remaining coordinates the transformed off-diagonal entries are M_vj/a in row u and M_ij−(M_vi M_uj+M_ui M_vj)/a off u. These formulas follow by solving the two old x coordinates from the two new x coordinates. Each surviving vertex's line is permuted bijectively.

The code reverses the digit changes, producing actual 17-tuples, then rechecks every reported tuple directly. A cross block of rank c between disjoint sets gives an upper bound n−c on projective nullity: deleting any T costs at most |T| from this block rank, and the surviving finite completion contains the remaining cross block. This permits an exact subtree rejection independent of all unspecified diagonals.

Two different vertex orders generated exactly the same 1,224 labelled vectors. For an additional independent test, all 760 symmetric zero-diagonal ternary matrices of orders one through four were considered. Direct scalar elimination exhaustively evaluated their 188,404 projective assignments, and every tail of the nullity distribution agreed with the reconstructed pivot recursion. No random sampling enters the P(17) result. To reproduce the calculation run `node verify_projective.js` and compare its JSON output with [the receipt](projective-census.json).

The coordinate-pivot approach belongs to the established tradition of isotropic systems and interlace polynomials. See A. Bouchet, [Graph polynomials derived from Tutte–Martin polynomials](https://www.sciencedirect.com/science/article/pii/S0012365X0500289X), and R. Brijder and H. Hoogeboom, [The interlace polynomial and the Tutte–Martin polynomial](https://rbrijder.win.tue.nl/chap_interlace_tutte_martin.pdf). The recursion and signs above are derived for the specific four-line ternary setting. This packet gives finite graph and field results. The registered asymptotic Erdős 77 theorem is still open.

## All rank-nine characteristics and moduli

The [exact spectrum](rank-nine-spectrum.md) characterizes every odd-characteristic rank-nine diagonal and every integer modulus admitting rank at most nine. Its necessity uses translated 10×10 minors, and its sufficiency reuses W16’s preceding quadratic factorization. In particular all odd primes other than seventeen in an admissible modulus are squares modulo seventeen, and seventeen may appear at most once.
