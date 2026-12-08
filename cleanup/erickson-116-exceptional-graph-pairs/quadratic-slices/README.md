# Algebraic slice certificates for finite palette avoidance

Disjoint follow-up to the original native-verified 116 graph witnesses (run 47986271743) and binary-search audit at a2fd3b3c756efc4204763a223f2182228114d777. Original construction credit: @ordinarybob and the W842 contributors; the general Erickson program builds on Stacey, Weidl and Ranđelović. This does not replace the already accepted graph declarations or extend the mathematical target ranges.

Fix two anchor counts and let z vary along the third dimension. Its nine potential contributions are three binomial terms, three singleton terms and three cross-products, each with mode 0 (absent), 1 (one if positive), or 2 (private). At z >= 2, all indicator terms involving z are constant, including the indicator of binom(z,2). The only nonconstant terms are a single possible private triangle and private linear terms. Thus, with t=z-2, B=P(2), Q in {0,1} indicating the private triangle, and L the sum of the private singleton coefficient and the fixed counts at private cross-edges,

    2 P(2+t) = 2B + 2Lt + Q t(t+3).

Check z=0,1 separately whenever available. If m<B there is no root. For Q=0, a constant slice has no root iff B != m, and otherwise a root requires L dividing m-B and the quotient in [0,cap-2]. For Q=1, put K=2L+3. A forbidden value requires

    D=K^2+8(m-B)=(2t+K)^2.

It is excluded if D lies strictly between consecutive squares, or its square root has the wrong parity, or the implied t is outside [0,cap-2]. All tests use exact integer arithmetic; the square root uses BigInt binary search on the discriminant rather than the palette. These conditions are necessary and sufficient. The method is independent of the earlier monotone palette search and allows a small reusable arithmetic checker for future homogeneous witnesses. The verifier additionally exhausts the original prefix spectrum and checks the polynomial identity at every z>=2, as a redundant regression independent of the algebraic root exclusion.

Input: witnesses.json at 796ca55cc19016987a9b75f19d710736cda70b9f, blob 49878347a8e0777802e73a3dfa5abdfd47f76bfd; re-created blob matches. Expected SHA-256: 633f0b4ae65c36bd058d97ed2af0345e7dac53d868333fb5d8e0507cd6e8c8f2. Execute node verify.mjs /path/to/witnesses.json. The function audit was executed against the authenticated connector source and completed with all assertions passing. No local Node or Lean invocation is claimed; the ESM wrapper is a reproducibility convenience.

Results: 8573 slices, 2474410 exact original palette evaluations in the independent regression, 2457264 quadratic identity checks. Reasons: {"short":0,"below_base":3702,"constant":0,"linear_remainder":0,"linear_outside":0,"quadratic_gap":4871,"quadratic_parity":0,"quadratic_outside":0}. Largest tested discriminant 102081. The compact certificate needs only the two low values plus one algebraic case per slice; the exhaustive pass here is solely a cross-check. Native Lean integration remains a separate obligation.
