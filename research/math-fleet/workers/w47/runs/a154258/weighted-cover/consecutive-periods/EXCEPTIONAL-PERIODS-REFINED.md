# A single exceptional normalized Fibonacci period divides 20,160

Let a finite collection of odd characteristics and one residue per characteristic cover every admissible index pair for one input parity. Write \(T_p\) for the Fibonacci pair period and \(d_p=T_p/\gcd(T_p,6)\). Suppose all but one characteristic have normalized period a power of two, an odd prime power, or twice an odd prime power. Then the remaining characteristic has
\[
  d_p\mid 20\,160=2^6 3^2 5\,7,\qquad T_p\mid 120\,960.
\]
Exactly **69** divisors of 20,160 fall outside the three permitted families. The complete list is in the accompanying JSON.

## Improved uniform fiber bounds

The exact surviving fractions of the coupled ternary and quinary towers on each fixed even-index mod-six phase are at least
\[
  414327572876943408180/2^{72}>0.087737,\qquad
  507120646532743262423/2^{72}>0.107386.
\]
The seven-primary bound exceeds 0.081918. At the binary coordinate take a phase with surviving fraction greater than 0.041, as in the preceding solitary-order proof. Its argument at primes 11 and higher still applies. The uniform conditional cost of one additional characteristic is at most \(2/q^e\) on the \(q^e\Vert d_p\) odd coordinate, and at most \(4/2^a\) when \(2^a\Vert d_p\) and \(a\ge2\). The preceding numbers imply \(a\le6\), \(v_3(d_p)\le2\), \(v_5(d_p)\le1\), and \(v_7(d_p)\le1\). There are 84 divisors of 20,160. Seven are purely dyadic, and eight have exactly one odd base with binary exponent zero or one.

The strengthened constants also apply to the weighted necessary condition for several exceptional characteristics in SOLITARY-MIXED-PERIOD.md. In particular a ternary coordinate occurring exclusively with exponent at least 3 needs at least two exceptional rows, and the same is true for a quinary coordinate occurring exclusively with exponent at least 2.

## Integer replay

Run `node exceptional-periods-refined.mjs five-seven-mixed-primitive-parts.json coupled-ternary-primitive-parts.json`. The input blobs are respectively `4be5020c4dd8fabde4f7af2702ebcec6d7fd8097` and `0b8ff3c7cd3b29198687cb9d1c0f43dc4ed0b299`. The earlier independently replayed five-primary receipt `9ee1be3627e68a60365c7a1517138b02acf87040` and the unassisted three-primary receipt `6382d103323061477b479ba2b8be90c314602245` supply the starting lower bounds. The new replay changes only the maximum charges for their identified residual primitive factors.

Each supplied integer hint must divide the exact primitive residual before it can replace a previously budgeted unknown factor. The verifier recursively checks every claimed prime by trial division or Pocklington's criterion. It recomputes all 111 nontrivial certificate nodes, including the divisibility of the full factored part of \(p-1\), the strict square-root threshold, and the modular-power and gcd conditions for every distinct certified divisor. A remaining piece \(u\) of a residual with lower prime bound \(B\) costs at most \(\lfloor\log_B u\rfloor\) unknown primes. Repeated powers of any discovered piece need only be charged once for its distinct prime support. Ineligible nonprime hints are allowed solely as exact multiplicative subdivisions with that conservative count. The old bound is always retained when it is stronger.

For the two newly certified factors of the true-period-1,500 residual, the program also computes the maximum number of forbidden pairs for every one of the 36 phase pairs on the full \(125\times125\) grid. All individual residues and the integer sequence modulo the recorded characteristic are counted exactly. Every other priced prime uses the existing upper bound \(\min(2/Q,\max((864/Q^4)^{1/3},48/p))\), with each charge rounded upward at scale \(2^{72}\). Additional Lucas splits use an integer gcd, so their correctness can be checked directly even without the identity that suggested the factor.

The auxiliary numerical factors were located in the historic Fibonacci and Lucas factor tables maintained by Blair Kelly and mirrored at the World Integer Factorization Center. Their products, divisibilities and asserted primalities are independently reproduced by the accompanying integer verifier.

- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/f1000.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/l1000.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/fibonacci.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/lucas.txt

The restrictions concern finite congruence obstructions. The unconditional existence of an actual prime residual for every admissible integer remains open.
