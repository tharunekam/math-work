# Complete mathematical counterexample (historical result)

Primary target: Erfan Masoumi's Conjecture 3 in the 22 July 2026 update, https://mathoverflow.net/a/499436 . Crosspost https://math.stackexchange.com/a/5091575 . This is not the original normalized determinant question MO180293, nor Conjecture 2.

For all m >= 2 and N >= 1, the conjecture asserts that for complex Hermitian positive semidefinite N-by-N matrices A_i,

    Re tr[(sum_i A_i)(sum_i A_i^(m-1))]
      <= (m-1) sum_i Re tr(A_i^m) + m Re tr(A_1 A_2 ... A_m).

The product is in the given order. There is no assumption sum_i A_i = I.

Take m=8, N=2. Let X=diag(11,14), Y=[[4,6],[6,9]], Z=[[4,-6],[-6,9]]. Use the tuple (X,X,X,X,X,X,Y,Z).

X is positive definite. Y=u u* with u=(2,3)^T, and Z=v v* with v=(2,-3)^T, so they are Hermitian positive semidefinite even over the complex domain. The rank-one identities Y^r=13^(r-1)Y and Z^r=13^(r-1)Z for integers r>=1 reduce every power to integer arithmetic.

The recorded independent exact calculation gives:

- sum_i A_i = diag(74,102).
- sum_i A_i^7 = diag(155537498,719363586).
- sum_i tr(A_i^8) = 11772349064.
- tr(X^6 Y Z) = 303397900.

Thus LHS = 84884860624, RHS = 7*11772349064 + 8*303397900 = 84833626648, and LHS-RHS = 51233976 > 0. All quantities are real. This is a full refutation of the universally quantified conjecture. It makes no claim about the smallest possible m.

## Evidence and limits

Original certificate SHA-256 8c4b21b8947978f3042e0a32c78a79e3a805f89ed9c429161fc5db296f1aafb1. The original root and independent reviewers recorded a successful exact arithmetic audit, a full standalone Lean proof, exact-type audit and unmodified local reference-checker PASS. Those exact frozen source files and receipts are **not present** in the recovered bundle. MISSING_ARTIFACTS.md identifies the expected bytes. The supplementary positive-definite family scripts preserved here are distinct later results; they do not inherit the original formal receipt. This archived human proof is not a new kernel check or a canonical publication.

Recover the frozen 19-file packet at original local commit f555b9fef6b3149c18a547af40fcb446bf20dc3f, or under an explicit collision-free transfer reconstruct the exact proposition and proof with fresh verification. Do not file the obsolete proposal as still open. Ask canonical maintainers through their authorized curation route for an already resolved, unregistered result. No cash-prize offer is verified for this lane.
