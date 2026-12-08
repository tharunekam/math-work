# Ramified extensions realize the missing rank of the Paley graph on 17 vertices

For a field K of characteristic zero, prescribe every off-diagonal entry of a 17×17 matrix to be the corresponding 0–1 Paley adjacency entry. Its diagonal entries may be arbitrary elements of K. The exact set of possible **minimum** ranks, as K varies, is **{9,12,13}**. All three values occur along one tower of finite extensions of ℚ, and along the explicit local tower

**ℚ₃ (13) ⊂ ℚ₃(√3) (12) ⊂ ℚ₃(√3,√17) (9).**

The 17-vertex Paley graph is an actual maximum-order graph avoiding both a red and a blue four-clique. The field dependence here concerns a fixed critical graph. The registered asymptotic Ramsey question remains open.

The [previous two-site rigidity proof](https://github.com/tharunekam/math-work/pull/525) shows that any fit of rank at most eleven in characteristic zero differs on at most two diagonal sites from a scalar root of d²−d−4. Over a field missing √17 that conclusion is impossible. Over a field containing √17, rank nine is attained and optimal. The [integer witness](https://github.com/tharunekam/math-work/pull/528) gives rank at most thirteen everywhere, and the [unramified rational calculation](https://github.com/tharunekam/math-work/pull/520) proves optimality of thirteen over ℚ and ℚ₃. The remaining issue is existence of a fit of rank twelve in a field missing √17.

## A residue chart with a single quadratic obstruction

Use any chart in [charts.json](charts.json). A digit 3 marks a reciprocal coordinate at infinity. T is the set of those sites and F is its complement. For i in T use zᵢ=1/dᵢ, and for i in F use zᵢ=dᵢ−dᵢ⁰ where dᵢ⁰ is the listed integral digit. Multiply rows in T by zᵢ. The resulting analytic matrix X(z) has unit diagonal in T, entries zᵢAᵢⱼ elsewhere in those rows, and ordinary finite diagonal dᵢ⁰+zᵢ outside T. A direct unit twelve-dimensional pivot on T together with the specified ordinary principal pivot leaves a symmetric 5×5 Schur complement S(z). Its entries are rational functions with integer coefficients and a common denominator det(P(z)) which is a unit at z=0 modulo three. Symmetry follows by first eliminating T, which contributes (I+EA_TT)⁻¹E with E diagonal; this is symmetric since (I+EA_TT)E=E(I+A_TTE).

Write s(z) for its fifteen upper entries. The constant s(0) is divisible by three; its linear derivative J modulo three has rank fourteen. The given row ℓ is a nonzero linear relation ℓJ=0 mod3. Direct calculation gives c=ℓs(0)/3 ≠0 mod3 and an explicit three-dimensional basis for ker J. These properties explain the earlier obstruction over ℚ₃: if π=3 then no perturbation z=πy can correct c.

Let v be a discrete valuation normalized by v(π)=1 and let e=v(3)≥2. Put z=πy. Choose fourteen independent rows of J. Divide those fourteen selected expressions sᵢ(πy) by π, and divide the final expression ℓs(πy) by π². The resulting fifteen functions have integral coefficients locally, since 3 is divisible by π² and ℓJ vanishes modulo three. Multiplying each by the common unit denominator gives polynomial equations over the valuation ring. Their vanishing is equivalent to vanishing of the full Schur complement, since the coefficient in ℓ of the omitted row is a unit.

Modulo π the first fourteen equations are Jᵢy = 0. The last is (3/π²)c+Q(y)=0, where Q is the quadratic part of ℓs at the original residue point. To compute Q on an integral lift of y, use ordinary integer residues modulo 27:
$$Q(y)=\tfrac12\,\ell\,(s(3y)+s(-3y)-2s(0))/9\pmod 3.$$
All divisors of nine in this formula are exact. The factor two is a unit. The [arithmetic verifier](verify-resolved.js) computes these values on all 27 tangent-space points, computes their derivatives by centered differences, and looks for a nonzero derivative of Q on ker J. Each infinity coordinate must also be nonzero in the tangent vector; this last test ensures every recovered original diagonal is a field element.

| Uniformizer relation | Digits at the 17 sites | c | Q(y) | Tangent gradient |
|---|---|---:|---:|---|
| π² = 3 | 00011123232230123 | 1 | 2 | (2,1,0) |
| π² = 6 | 00123101331222313 | 1 | 1 | (0,0,2) |
| v(3) ≥ 3 | 00011123232230123 | 1 | 0 | (2,2,0) |

In all three rows the gradient is nonzero on ker J. Thus the full fifteen-by-seventeen derivative has rank fifteen. Fix the two free coordinates at their listed residue representatives. The multivariate Hensel lemma produces an exact solution for the fifteen remaining coordinates since the corresponding square Jacobian is invertible. The fifteen entries of S therefore vanish, and each reciprocal πyᵢ stays nonzero at the marked infinite sites. Returning to ordinary field-valued diagonals gives a genuine fit of rank twelve. A proof of the multivariate lifting theorem is in the [CRing Project, Chapter 11, Theorem 3.6](https://math.uchicago.edu/~amathew/chcompletion.pdf). The [Lean file](RamseyPaleyRamified.lean) supplies three explicit right inverses over F₃ and the corresponding full-rank consequences. The general lifting and graph application are written proofs.

## Ramification and the number-field tower

For a finite extension of ℚ₃ with odd residue degree, √17 is absent, since 17 reduces to the nonsquare 2 in the residue field. If e≥3 the third row applies directly. For e=2, the unit π²/3 has either square class 1 or square class 2 because the residue degree is odd. Hensel lifting square roots of units shows that the field contains ℚ₃(√3) or ℚ₃(√6); the corresponding first or second row then applies. Thus **every ramified finite extension of ℚ₃ of odd residue degree has minimum twelve**. Every extension of even residue degree has minimum nine, since 17 acquires a square root. The [curve argument and Frobenius corollary](large-residue-fields.md) additionally settle all odd residue degrees ≥101, including unramified fields, and give a positive-density set of rational primes with minimum twelve.

There is also a number field realizing twelve. Use the first row over ℚ₃(√3), fix the two free parameters at their ordinary integer representatives, and clear the unit pivot denominators in the remaining square system. This gives fifteen polynomials over ℚ(√3) in fifteen unknowns. At the solution their determinant of partial derivatives is nonzero. To see that all solution coordinates are algebraic, let L be the subfield generated by them. If L had positive transcendence degree over ℚ(√3), a derivation of a transcendence basis sending one basis element to one would extend over the finite separable algebraic extension to L. Differentiating the fifteen equations gives the invertible Jacobian times the vector of derivatives of the coordinates equal to zero. Thus all coordinate derivatives vanish, contradicting the chosen derivation. L is a finite extension inside ℚ₃(√3) and hence still omits √17. The tower ℚ ⊂ L ⊂ L(√17) now attains the three minima. The proof establishes existence of L; its degree and a defining polynomial have not been computed.

## Direct precision checks

For each of π²=3, π²=6 and π³=3, the verifier separately reconstructs the full Schur complement by matrix elimination over a finite quotient of ℤ[π], computes the Jacobian by one-digit perturbations, and fixes the two free coordinates. It solves 128 successive fifteen-dimensional correction systems. All fifteen Schur entries vanish modulo π¹³⁰ in each final matrix. The [receipt](resolved-receipt.json) contains all 384 correction vectors, the three Jacobian matrices, the complete final coordinates and the exact working precision. Run `node verify-resolved.js` to reproduce its JSON output.
