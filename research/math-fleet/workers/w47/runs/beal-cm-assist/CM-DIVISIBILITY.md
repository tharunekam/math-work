# Cyclotomic complex multiplication and the divisibility step

The parent is the public signed reduction by @njridings, blob ae7640dec35b85457d528fe98ed5ee82a4c8fff9. In the proof of Jaswal's Theorem 6.15, the argument for divisibility ends inside Proposition 6.6(a). That proposition uses a self-twist of the residual representation by the quadratic character for the cyclotomic extension. The newform has trace zero at the prime above 2. When Y is even, the Frey trace at the same prime is −1. The registered branch has odd Z, so excluding even Y forces even X.

At 3 the registered branch already assumes 3 does not divide Z. One remaining conductor case has split characters. At an element g where the unramified twist is −1, both g and gh have trace zero for each inertia element h. Subtracting the two trace equations gives equality of the two inertia characters. Their product on inertia is 1, so each squares to 1. The incompatible inertia type then excludes that case. The other conductor case uses the irreducibility of the restriction to inertia and Clifford theory.

CMLocalTrace.lean contains the matrix trace computation over an arbitrary field of characteristic different from two, its precise signed parity consequence, and the split-character calculation. The construction of the Frey representation, its level-lowered CM eigenform, the trace at 2 when Y is even, and the inertia types at 3 remain mathematical obligations. The assertions proved about matrices and characters carry those hypotheses explicitly.

Primary source: Manvir Jaswal, *Real multiplication and the generalized Fermat equation x⁵+y³=zᵖ*, Proposition 6.6 and Theorem 6.15, pages 50 and 56. https://manvirjaswal.github.io/papers/x5-y3-zp/jaswal-x5y3zp.pdf
