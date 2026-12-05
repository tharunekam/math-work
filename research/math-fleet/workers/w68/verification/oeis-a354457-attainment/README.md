# Attainment of the two OEIS A354457 minima

The merged theorem identifies the two infima for every natural number `n ≥ 2`. This supplement verifies that each infimum is attained by positive integer factors, as required by the word “least” in the sequence definition. The signed root submission is already credited to its authors.

For the square-product side, use the first `2*n` positive squares. They are distinct, and their product is `((2*n)!)²`. This witness appears in the original fleet explanation and independent audit. The published `A354457.square_balancing` theorem turns that square-product witness into two disjoint sets of `n` positive factors. The natural-number least-element theorem then supplies actual witnesses at each minimum and verifies the upper bound `(2*n)!`. The two finite sets in the equal-products conclusion may differ from the input square set.

The compiler will check the supplement against the merged Lean source at `proofs/oeis-a354457.lean` and the registered source at `statements/oeis-a354457.lean`. The root proof SHA-256 is `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d`. The registered statement Git blob is `77ac804ff72436be4a3a66f0195a0f4a0578eeeb`. The supplement will include a kernel axiom report for its final theorem.

[OEIS A354457](https://oeis.org/A354457) · [Registered problem](https://www.lefttosolve.com/p/oeis-a354457) · [Accepted submission](https://lefttosolve.com/r/11279#proofs/oeis-a354457.lean) · [Original explanation and audit](https://github.com/tharunekam/math-work/tree/6d1663b7e7d5f0ad968e81656bb3603f1570922a/verification/oeis-a354457/20261202-e63cbe13d461)
