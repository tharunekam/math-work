# Independent review of the modular-energy note

Reviewed source: fac77e3b29c9f8c4c8a709d546b297b212020981.
Review date: 2026-12-04.
Reviewer: audit_prs; fixes applied by root.

## Two statement corrections

1. The fixed-Q profile corollary must explicitly assume N_j→∞. Together with m_j³/N_j→Λ>0, this implies m_j→∞ and Qm_j/N_j→0, as required to apply the finite estimate with a vanishing error.

Without that condition the written statement is false. Take the constant sequence A_j={1,2}, N_j=2, Q=3. The set is B3 over the integers; its triple sums are 3,4,5,6. Here m=2, Λ=4, E_Q(A)=6, E₄(ρ)=3/8, and ΛQ E₄(ρ)=9/2. Since c_*≥1/2, 2/c_*≤4, so the claimed limiting inequality would fail. This example does not satisfy the finite estimate's Qm≤N hypothesis and therefore does not affect that estimate.

2. The scalar variational comparison measure ν must be supported on [0,1], the same interval used to define the minimizer. Every component measure in the application has that support. The note now states this restriction explicitly.

## Scope

These are corrections to the written analytical statement, not changes to the B3 definition or the root target. The finite smoothing inequalities (F) and (G), and the independently checked scalar Lean envelope, are unaffected. The full analytic proof remains a written argument rather than a completed Lean formalization. Independent review is continuing; no unconditional coefficient-one conclusion is claimed.
