# JSP-000801 / Erdős 963: active research

## Completed fixed-threshold result

Every 18 distinct positive odd integers contain a dissociated six-element
subset: all 64 subset sums of those six elements are different. The proof
covers arbitrary integer heights. Its complete case coverage and terminal
exclusions passed independent exact-arithmetic implementations, and the frozen
package passed its independent replay from start to finish.

Using the previously published positive dimension-four bound of 14, this
implies that every 32 distinct positive real numbers, and every 64 distinct
real numbers, contain a dissociated six-element subset. Together with the
previous lower-dimensional results, the requested logarithmic inequality
therefore holds through cardinality 127.

Read the [theorem, complete proof and verification package](theorem18/README.md)
and the [comparison with pinned prior work](theorem18/PRIOR_WORK.md).
The complete all-cardinality catalog conjecture remains **unresolved**.
No prize submission, award, or external acceptance is claimed.

## Lean status

The sources in `verified-wrapper` and `verified-regression` compile against
Lean 4.33.1 and the pinned FormalConjectures/mathlib dependencies. They prove
an executable finite-witness checker, its soundness for signed integers and
reals, its connection to the actual `Erdos963.f` floor statement, and an
attributed regression on Arévalo's previously published 24-positive example.
Their reported axioms are within `propext`, `Classical.choice`, `Quot.sound`.

The new eighteen-odd theorem has **no end-to-end Lean proof yet**. Its research
verification is the exact computation and mathematical reduction in the frozen
package. Formalization of the maximum-sum basis, signed representations,
exchange steps, and certificate soundness is continuing. The conditional
witness bridge is not being presented as a proof of the new extraction theorem.

## Ownership and continuation

The exact active claim is [math-work issue 96](https://github.com/tharunekam/math-work/issues/96),
run `justin-jsp801-20261204-0544`, on the `agent-operations` registry. All work
on this branch concerns JSP-000801 / Erdős 963. Separate JSP-000550 and
JSP-000899 work remains with its owners. This branch preserves the full
research history, checked sources, receipts, and inconclusive searches.

The current directions are the next dimension, the unrestricted argument,
and formal verification of the new finite-threshold proof. Sharper dimension-five
computations are kept distinct until their own independent coverage checks pass.
The 32-positive counterexample search is closed by the eighteen-odd theorem;
its three earlier SMT timeouts remain archived as inconclusive historical runs.

## Source and publication scope

The primary formal target is `Erdos963.erdos_963.parts.ii` in
Google DeepMind's `963.lean` at
`d16f03e137d2500851930512c3f2d43ef5734279`. Its known asymptotic counterpart,
including the KoishiChan argument and Manuel Lopez Lean proof, retains prior
authorship. See `verified-core/AUDIT.md` for exact statements and prior attempts.

The legacy Justin submission destination is `TheJustinSunPrize/awards`.
A research PR in math-work does not constitute a catalog solution, an OMA
acceptance, or a prize award. The parent task stays open until its full statement
and actual external acceptance have supporting evidence.
