# Empty squares force a lower-degree row correlation

Write f_i:F₂ⁿ→F₂ for the indicator that the cube edge in direction i at a vertex is retained; f_i ignores its i-th bit. Suppose all rows have algebraic degree at most d≥1. For i≠j write V_ij and F_ij for the probabilities of an empty and a full square on this pair. Write X_i=(−1)^{f_i} and β_i=max_{deg h≤d−1}|E X_i(−1)^h|. Then every graph satisfies

    |V_ij−F_ij| ≤ (β_i+β_j)/2.

In particular, for a square-free graph every pair with a vacant square has V_ij≥2^{−(3d−2)}, and at least one of its two rows correlates at least this strongly with a lower-degree phase. The minimum positive pair vacancy is sharp for each d. The four possible comparison polynomials are explicit.

## Proof

Set u=D_j f_i, w=D_i f_j. Both ignore the i,j bits and have degree at most d−1. On L={u=w=0} both parallel pairs are constant. There the sum X_i+X_j is two on empty faces, minus two on full ones and zero otherwise. Thus E 1_L(X_i+X_j)=2(V_ij−F_ij). Expand 4·1_L=1+(−1)^u+(−1)^w+(−1)^{u+w}. This gives the inequality and selects the comparison from 0,u,w,u+w.

When F_ij=0, f_i f_j vanishes on L. The empty indicator over F₂ is therefore

    (1+u)(1+w)(1+f_i+f_j).

It depends only on the n−2 transverse coordinates, since on L both rows ignore the two marked bits. Its degree is at most 3d−2, including after setting the marked bits to zero. A nonzero multilinear polynomial of degree at most r takes value one on at least a 2^(−r) fraction of its cube: pick a top-degree monomial and freeze all other bits; its coefficient is unchanged and at least one assignment on its bits is nonzero. This proves the minimum and the correlation claim.

For sharpness take two new marked axes i,j and three disjoint sets of transverse bits of sizes d−1,d−1,d. Let U,W,T be their respective full monomials. Put f_i=x_j(1+U), f_j=1+T+x_i(1+W), with sums and products over F₂. Take every other row to be full transverse parity. All squares involving one of those rows have exactly one of the two parallel edges in that direction. The remaining pair can have both pairs constant only on U=W=1; there the i-edges are absent and both j-edges equal 1+T. Thus the graph on Q_{3d} is square-free and has exactly one empty square, with V_ij=2^{−(3d−2)}. This sharpness is for the minimum vacancy.

## A covered set of directions of high analytic rank

For a polynomial f of degree at most d let T_f(h₁,…,h_d)=D_{h₁}⋯D_{h_d}f, independent of the base point and multilinear. Its analytic rank is −log₂ E(−1)^{T_f}, allowing infinity. Repeated Cauchy–Schwarz for the Gowers U^d norm gives β_i≤‖X_i‖_{U^d}: multiplying by a phase of degree less than d preserves U^d and |E X|≤‖X‖_{U^d}. By the derivative definition, ‖X_i‖_{U^d}^{2^d}=2^(−arank T_{f_i}). Consequently the set of axes with analytic rank strictly greater than (3d−2)2^d spans only covered coordinate subcubes. For cubic rows the cutoff is 56. Presenting a low-vacancy graph requires no rank hypothesis here; the cutoff gives one sufficient condition for zero vacancy on a specific set of axes. It does not assert that 56 is sharp or bound the size of that set. The quadratic polar-rank threshold in quadratic_subface_descent.md is sharper for d=2.

There are covered cubic examples in which almost all axes have arbitrarily high analytic rank and every axis is exactly balanced. Index m=4^t coordinates by the points of affine space over F₄ and put G=Σ_L ∏_{i∈L}x_i, the sum over its four-point affine lines. Each pair of points determines a unique line, so D_i G is a sum of (m−1)/3 cubic monomials on disjoint triples. The trilinear derivative of one triple xyz is the three-dimensional determinant in characteristic two. Its bias is 22/64: the first two vectors are linearly dependent in precisely 8+7·2 of the 64 choices, and otherwise averaging over the third gives zero. Independence of the triples gives analytic rank ((m−1)/3)log₂(32/11). To obtain balanced rows, append two coordinates z,w after the m main coordinates, take the full potential G'=G+zΣ_i x_i+zw, and take the row on axis i to be the prefix parity of preceding coordinates plus D_i G'. Every square has odd edge parity since cross derivatives of the potential cancel and the prefix rows have odd square parity. The main rows have an independent z term; the z and w rows are respectively w and the parity of the main bits. All are exactly balanced.

## Stability for approximate polynomial rows

Let an arbitrary square-free graph have row distances δ_i from polynomial approximants of degree at most d. A square on i,j meets an approximation error with probability at most e_ij=2(δ_i+δ_j). Its original vacancy is at most (β_i+β_j)/2+2e_ij using the approximants' β, because the approximating full probability is at most e_ij and the vacancy changes by at most e_ij. When e_ij<2^(−(4d−2)), the approximating pair is itself square-free: its full indicator is f_i f_j(1+u)(1+w) of degree at most 4d−2 and has mass below its minimum positive value. If both approximating analytic ranks now exceed (3d−2)2^d, the original pair has vacancy at most e_ij. This permits a growing set of genuinely covered approximating directions or vanishing vacancy in the corresponding original directions without requiring global approximant compatibility.

The executable tests every one of the 65,536 Q4 row pairs (50,625 have no full marked square), checks the signed identity also on forbidden-square examples, rebuilds all squares of sharp actual Q3/Q6/Q9/Q12/Q15 examples, and independently counts the cubic triple bias and the F₄ incidence partitions.

## The exact balanced refinement

Translation invariance simplifies the first bound to an identity with just two cross terms:

    4(V_ij−F_ij) = E X_i+E X_j
                  + E[X_i(−1)^{D_i f_j}] + E[X_j(−1)^{D_j f_i}].

Indeed X_i(−1)^u=X_i shifted by e_j, and (−1)^w is invariant under this shift, since row j ignores j. Pairing these terms in the four-phase expansion above, and then exchanging i,j, proves the formula. If both rows are balanced and the graph is square-free with a vacant ij square, at least one cross correlation is ≥2V_ij. Among exactly balanced rows it therefore suffices to take the analytic rank cutoff (3d−3)2^d, equal to 48 for cubic graphs. For d=1, two balanced affine rows can never span an empty square in a square-free graph, directly from this same identity.

For every d≥2 even the sharp minimum positive V_ij above is attained with *all* directions exactly balanced. With U,W,T as before, choose one variable u₁ of U and one w₁ of W. Use f_i=1+w₁+x_j(1+U) and f_j=u₁+T+x_i(1+W). On U=W=1 these agree with the earlier witness. On U=1 the first row is balanced by w₁; on U=0 it is balanced by x_j. On W=1 the second row is balanced by u₁; on W=0 by x_i. Every auxiliary row is full transverse parity. All actual edge counts and all squares of these balanced Q6/Q9/Q12/Q15 examples are checked in the companion replay.

## Exact minimum for two different balanced row degrees

Let both marked rows be balanced, with degree bounds 1≤r≤d. All other rows in the examples below are balanced transverse parities. The minimum strictly positive vacancy of a direction pair in a square-free graph is as follows.

| Degree bounds | Minimum positive pair vacancy |
|---|---|
| r=d=1 | Every pair is covered |
| r=1, d=2 | 1/4 |
| r=1, d≥3 | 2^(−(2d−1)) |
| 2≤r≤d | 2^(−(r+2d−2)) |

The empty indicator has degree at most (r−1)+(d−1)+d. For r≥2 the preceding balanced example works unchanged with U,W,T on r−1,d−1,d respective variables; both u₁ and w₁ exist.

For an affine f_i, a square can be empty only if D_j f_i=0 identically. Here the balanced cross identity reads 4V_ij=E(−1)^{f_i+w}, w=D_i f_j. At d=1 this vanishes; at d=2, a positive affine-phase expectation must equal one. The 1/4 value is realized by f_i=a, f_j=b+x_i a, on independent a,b. At d=3 the transversal lower bound V_ij≥1/32 forces the bias of f_i+w to be at least 1/8. Its quadratic polar rank is therefore at most six: the square of the absolute quadratic bias is either zero or 2^(−rank), by averaging the first derivative over the radical. Adding the affine f_i does not change this polar rank.

The cubic case attains both bounds. Take six independent bits a,s,b₁,b₂,c₁,c₂; write U=b₁b₂, W=c₁c₂ and w=as+U+W. Set f_i=a and f_j=x_i w+(1+a)(1+U). On a=1 the j row cannot give two retained edges, so no marked square is full. Emptiness is exactly a=0,U=W=1 of mass 1/32. The correlation E(−1)^{a+w} is 1/8: averaging over a selects s=1, while each of U,W has sign mean 1/2. The short identity gives E X_j=0 even before assuming the second row balanced: the affine row has mean zero, D_j f_i=0, and 4V_ij=2 E X_j+E(−1)^{a+w}. Thus f_j is balanced and the polar rank of w is six.

For every d≥4 let U and W be monomials on disjoint sets of d−1 bits with designated first bits b₁ and c₁. Use independent bits a and 2(2d−5) further bits supporting a quadratic Q that is a sum of 2d−5 disjoint two-bit monomials. Put

    t=(1+b₁)(1+c₁),
    w=a t+U+W+(1+b₁)Q,
    f_i=a,       f_j=x_i w+(1+a)(1+U).

Since d−1≥3 the indicated w has degree at most d−1. The same argument excludes full squares. At a=0,U=1, one has w=1+W, so emptiness again is exactly a=0,U=W=1. Its mass is 2^(−(2d−1)). Averaging (−1)^{a+w} over a leaves t=1, which forces b₁=c₁=0 and makes U=W=0. The residual mean is therefore (1/4) E(−1)^Q=2^(−(2d−3)), exactly 4V_ij. The short identity again proves balance. The checker explicitly counts all marked faces in these affine/mixed examples at d=2,3,4,5, including the Q21 construction.
