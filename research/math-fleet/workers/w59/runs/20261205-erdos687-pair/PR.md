This batch reduces `Erdos687.erdos_687.parts.iii.R5.H2.R1.H2` to a counting estimate for prime residue classes and proves the finite counting step `R1.H1`.

Write $P_x$ for the product of the primes up to $x$. A phase $b$ covers an interval if each integer in the interval is congruent to $b$ modulo at least one allowed prime. If one phase modulo $P_x$ covers $[1,X]$ using primes up to $x$, then every one of its $P_X/P_x$ lifts modulo $P_X$ covers the interval using primes up to $X$. The proof constructs the lifts and proves injectivity.

The remaining `R1.H2` asks whether, for each integer $k\ge 2$ and all sufficiently large $x$, the proportion of covering phases modulo $P_X$ is strictly below $1/P_x$ at $X=x\,2^{\lfloor (\log_2 x)/k\rfloor}$. The reduction proves that this estimate would imply the parent bound $y^k\le x^{k+1}$. This estimate and Erdős 687(iii) remain open.

The official checker accepted the reduction and the H1 proof against upstream `fa859800816d3f5a8265d736c5c347aeea86adab` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Both receipts show empty error lists and only `propext`, `Classical.choice`, and `Quot.sound`. [Reduction receipt](https://github.com/tharunekam/math-work/actions/runs/47497466359) · [H1 receipt](https://github.com/tharunekam/math-work/actions/runs/47501674452)
