# Maximality of the archived unbalanced 40-point boards

The independent replay checks 890 boards with half sizes 21 and 19, 247 with sizes 22 and 18, and 17 with sizes 23 and 17. Reflection gives 2,308 distinct boards. Each of their 115,400 single-site extensions contains a four-term arithmetic progression with positive difference. Run `maximality-replay/check_extensions.py` as described in that directory to regenerate the receipt.

To obtain an upper bound of 40 from these data, a proof must cover every unbalanced progression-free 40-point board. Given that coverage, a 41-point counterexample would have an unbalanced 40-point deletion. If its left half has 20 points, remove one of those 20. If it has 21, remove one of the 20 in the right half. In every other case removing any occupied point leaves a left count different from 20. Reinserting the removed point contradicts maximality. Any larger counterexample contains a 41-point one.

The stock Lean work checks the archived board list, its saturations, and the conditional deletion argument separately. The complete enumeration of unbalanced boards is an additional mathematical obligation.
