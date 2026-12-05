# An infinite family with three positive square-producing inputs

Lean verified MO511399.Three.unbounded for every natural lower bound B. It supplies n≥B and three distinct positive coefficients 4489n+2408, 7056n+3785, 3519376n+1887881 for which 70, 87 and 126697536n+67963728 give squares. Increasing n grows all three coefficients. The two fixed inputs and the third input are distinct for every such n.

Three.lean verifies the seed and cubic factorizations. Period.lean builds a positive norm-one Pell unit that preserves the required congruences, using an explicit binary addition chain. Infinite.lean proves preservation of both square equations and strict growth, then iterates to an arbitrary lower bound. The output is an unbounded family theorem. The registered MO511399 goal needs six positive inputs on a single triple.

All five sources in the receipt passed at research commit c907dc3b4bd3cd326bc97ddd61e2597c42a2f0ec, Actions run 47468685070 and job 145511700577. The action used Lean 4.33.1. The downloaded artifact 15910597714 has SHA-256 6b6b505af2197f49ce4339324d6292f05505cc7b0386274a9d123d28d1bbbd18. Each exact command, exit code, output digest and axiom set is in receipt.json. The canonical root statement was imported only by the sufficiency lemma. The three family sources are independent of its open declaration.
