# Least-additional-prime refinement

The original class specifies every prime divisor up to a cutoff. If fewer than the target number of prime factors have been selected, a qualifying positive pronic number has a least additional prime divisor. For each possible least prime p, the recursive branch inserts p and records every intervening prime as absent. These branches are disjoint and cover every qualifying number in the parent class.

If the class has selected product D and still needs h primes, a possible least additional prime at index j must satisfy D times the product of the h consecutive primes starting at j at most U(U+1). Each such prime also satisfies p at most U+1, since it divides one of the two consecutive positive factors. The search explicitly records an unresolved case if its finite prime table cannot establish that the remaining branches are impossible.

The refinement threshold uses an estimated root count to choose which complete representation to execute. Every resulting leaf uses the original repeated-period meet-in-the-middle CRT algorithm, exact omitted-prime test, complete power removal, and minimum residual-prime-product bound.

Four exhaustive positive-case regressions compare all indices through 100, 1000, 2000 and 10000 against direct factor counts. The level-5 test reproduces all 6518 positive cases. An initial validation exposed an unclosed refinement bound for small targets. The explicit p at most U+1 bound resolves that finite-table issue, and the complete regressions now have zero unresolved cases.

For index 30, the midpoint of the 18-prime class family reduced from 2367538 raw CRT candidates to 473. Its exact-prefix matches reduced from 1720101 to 336. The refined execution took one millisecond in the recorded arithmetic pilot, compared with 4888 milliseconds in the original pilot. These are arithmetic measurements. Lean verification remains pending, and this refinement does not trigger the larger kernel certificate matrix before the independent native pilot passes.
