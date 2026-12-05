# Orders of regular quadrilateral-free graphs

For every natural degree $k$ and every even $n$ with
$4(2k^3+k^2)+2 \le n$, there is a simple $k$-regular graph on
`Fin n` in which distinct vertices have at most one common neighbor.
`CubicEvenOrders.possible` proves this without any hypothesis on prime gaps or
finite fields. The order threshold here is an upper bound.

The marks $a_i=2k^2 i+i^2$ form a Sidon ruler for $0 \le i < k$.
Two equal mark sums have the same high and low digits because each sum of low
digits is less than the base. Two integers with a prescribed sum and sum of
squares are determined up to interchange. For $m=n/2$, join $x$ on the
left to $y$ on the right whenever $y-x \equiv a_i \pmod m$. The kernel proofs
give a bijection with all $k$ neighbors on each side. Two common neighbors
would give two equal sums of marks, which the Sidon property resolves by
identifying two vertices. The bound on $m$ makes the integer sums unique
even after reduction.

`QuadraticTail` also proves the following conditional refinement. A ruler
of length at most $2pk$, with $p<2k$, suffices for every even order
$n \ge 16k^2$. An additional odd regular graph of order $a$ suffices
for all orders $n \ge 16k^2+a$ by taking a disjoint union. In particular
an odd anchor of order $(k+1)(q-1)$ for $q \le 2k$ gives all orders
$n \ge 18k^2+2k$. The unconditional construction above has no dependency
on either input to this refinement.

The executable examples build the prime ruler and characteristic-two line
construction at seven even degrees, and check both parities. Every symmetry
test, diagonal test, neighbor count and two-step endpoint uniqueness test runs
against explicit adjacency lists. The local Lean receipt records five modules
and their axiom audits. The examples and the order bounds leave the open
linear-width obstruction near $k^2$ unresolved.
