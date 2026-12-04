# JSP-000801 / Erdős 963: active research

## Completed fixed-threshold results

Every **14 positive reals** and every **28 arbitrary distinct reals** contain
five dissociated elements. The matching 13-positive and 27-real examples show
both thresholds are sharp. The [standalone Lean sources](verified-real-bounds/README.md)
include the full positive-real specialization and sign-count reduction. All
twenty-nine local modules passed independent verification; the receipt and logs
are in `review/real-bounds-checked`.

The [unique thirteen-positive classification and graph proof](theorem26/README.md)
also improve the dimension-five upper bound: **27 positive reals** or **54
arbitrary reals** force six dissociated elements. This latter result combines
exact computer-assisted proofs, including the sharp fifteen-odd theorem. It
has passed mathematical review, independent component checks and fresh replay,
but has no end-to-end Lean proof yet.

[Research PR 113](https://github.com/tharunekam/math-work/pull/113) merged the
complete sharp eight-odd Lean theorem and sharp fifteen-odd proof archive at
`1e2fb40c8940e5d1203df0ac76c3257e042047b4`.

Every **15 distinct positive odd integers contain a dissociated six-element
subset**. This threshold is sharp: the fourteen odds
1,3,5,7,9,11,13,15,17,19,21,23,27,29 have dissociated dimension five.
All 38,225 fixed systems passed independent exact checks. Independent flat
inventories, complete menu comparisons in ranks zero through three, and the
separate finite rank-four search close every case at arbitrary integer heights.
The [complete sharp proof archive](theorem15/README.md), all checked components,
and independent receipts are preserved in this branch.

Every **8 distinct positive odd integers contain a dissociated five-element
subset**. The seven odds 1,3,5,7,9,11,13 show sharpness. The complete theorem
has also compiled in Lean using the actual `AddDissociated` predicate and only
the standard axiom footprint. Independent clean replay passed all seventeen local modules. The immutable
Lean packet is in [verified-odd8](verified-odd8/README.md), and the independent
compiler receipt is in `review/odd8-lean-clean/RECEIPT.json`. The direct computational proof and
review are in `theory/odd8` and `review/ODD8_REVIEW.md`.

## Earlier integrated milestone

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
The eighteen-odd archive and Lean maximum-basis lemmas were integrated through
[math-work PR 111](https://github.com/tharunekam/math-work/pull/111), merge
`ebbb5cad54167cd250528d581b6a1e7834dd25a5`. The receipt is in
`research-integrations/PR111.json`.

The complete all-cardinality catalog conjecture remains **unresolved**.
No prize submission, award, or external acceptance is claimed.

## Lean status

The sources in `verified-wrapper` and `verified-regression` compile against
Lean 4.33.1 and the pinned FormalConjectures/mathlib dependencies. They prove
an executable finite-witness checker, its soundness for signed integers and
reals, its connection to the actual `Erdos963.f` floor statement, and an
attributed regression on Arévalo's previously published 24-positive example.
Their reported axioms are within `propext`, `Classical.choice`, `Quot.sound`.

The new fifteen-odd and eighteen-odd theorems have **no end-to-end Lean proof yet**. Their research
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
and formal verification of the new finite-threshold proofs. Producer-only
extremal classification work is kept distinct until independent review passes.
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
