# A primitive Gaussian Fermat–Catalan identity

The following Gaussian integer identity was obtained during the search for a further example in Ed Pegg Jr.’s published challenge.

```
(26823i)^7 + (1451071247740792 − 1451071247740792i)^2 = (24216156455i)^3
```

The scalar equality is 26823⁷ + 2 · 1451071247740792² = 24216156455³. The reciprocal-exponent sum is 41/42. All bases have norm greater than one. Exact Gaussian Bézout certificates for the three pairs are recorded in independent-arithmetic.json. That record also verifies that even the smallest of the three powered-term norms exceeds the largest such norm among the eleven cited Gaussian and nine classical nonunit representatives. Hence no permutation, common unit, simultaneous conjugation or regrouping of the same powers can identify this example with one of those twenty.

The reproducible derivation uses equation (7.4) and the covariants in §§7.1–7.3 of B. Poonen, E. F. Schaefer and M. Stoll, *Twists of X(7) and primitive solutions to x²+y³=z⁷*, Duke Mathematical Journal 137 (2007), 103–158. The rational model uses A=−30, B=272 and the quartic point (4:−20:1). Their primitive rational classification concerns different coefficients. Their general quartic and covariants are prior work.

CandidateCore.lean verifies the power sum, norm and coprimality conditions with exact Gaussian arithmetic in Lean 4.33.1. The accompanying axiom report records no dependencies for the theorem. Machine validation against the official site checker, historical priority beyond the comparison set, and sponsor recognition remain to be established. This identity addresses the explicit construction question. The general finiteness conjecture remains open.

The source of the challenge is https://mathpuzzle.com/Gaussians.html and the source of the quartic construction is https://math.mit.edu/~poonen/papers/pss.pdf.
