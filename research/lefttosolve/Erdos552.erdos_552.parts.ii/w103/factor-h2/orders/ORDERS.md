# Orders of regular quadrilateral-free graphs

The theorem `Ramsey552.PrimePartial.possible` constructs a simple, four-cycle-free,
$k$-regular graph on exactly $n$ vertices whenever $p$ is an odd prime, $k$ is
even, $k\ge2$, and $(k+1)p\le n\le p^2$. It allows any remainder on division
of $n$ by $p$. Its conclusion gives an explicit vertex type `Fin n` and a
bijection from `Fin k` to each vertex's neighbors.

- [Finite construction and proof](PRIME_PARTIAL.md)
- [Exact Lean theorem](PrimePartial.lean)
- [Bounded primality check and consequences](TruncatedOrders.lean)
- [Independent finite examples](prime-partial-examples.json)
- [Relation to the regular Turán question and Erdős 552(ii)](REGULAR_TURAN.md)

The proof arranges $t=\lfloor n/p\rfloor$ full classes and selects the remaining
fiber labels in a final class. It deletes a matching across pairs of inverse
class labels, then joins the freed vertices to the selected new vertices.
The involution on the partial class makes the neighbor counts exact for either
parity of $n$. The resulting graph is a subgraph of the affine prime-field graph.

Bertrand's theorem places a suitable prime above $\lfloor\sqrt n\rfloor$
at every order $n\ge 4(k+1)^2$. A prime in the integer interval from
$k+c+3$ to $k+2c+1$ certifies every order in the Erdős square band for
that degree. The earlier Sidon-ruler development gives an unconditional
elementary construction at all even orders $n\ge4(2k^3+k^2)+2$.

The pure Lean sources include the finite construction and the implications
from standard number-theoretic statements. Their receipts contain the observed
axiom outputs. The companion Mathlib modules connect these statements to
Mathlib prime numbers, ordinary graph degrees and four-cycle containment.
