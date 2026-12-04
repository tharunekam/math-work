# Global route: what multiplicative descent can and cannot transfer

These are internal auxiliary results for the full Erdős 647 investigation.
They do not establish a witness or a universal disproof. The target remains

\[
\exists n>24\quad\forall m<n,\quad m+\tau(m)\le n+2.
\]

Writing a predecessor as `m = n - k`, an obstruction is
`tau(m) > k + 2`. A tempting descent argument would multiply an obstruction
at a smaller endpoint by a factor `d`, obtaining the predecessor `d*m`
at backward shift `d*k`. This requires `tau(d*m) > d*k + 2`.

## An infinite counterfamily, including coprimality

For every integer `d >= 3`, choose a prime `q > d` and put

\[
m=q^{3d},\qquad k=3d-2.
\]

Then `gcd(m,d)=1`, `k>0`, and

\[
\tau(m)=3d+1>3d=k+2.
\]

Every `d >= 3` has at most `d-1` positive divisors: all are in
`{1,...,d}`, while `d-1` is absent. To check the absence, a divisor of both
`d` and `d-1` divides `1`, which is impossible for `d-1 >= 2`.
Coprime multiplicativity therefore gives

\[
\begin{aligned}
\tau(dm)
&=\tau(d)(3d+1)\\
&\le(d-1)(3d+1)\\
&=3d^2-2d-1\\
&<3d^2-2d+2=dk+2.
\end{aligned}
\]

Thus coprimality does not repair transfer by any multiplier at least three.
There are arbitrarily large such countermodels for each `d`, because the
prime `q` can be arbitrarily large. The Lean statement currently asserts
one countermodel for each `d`; its explicit construction gives the stronger
unboundedness observation without any assumption on prime tuples.

`ScalingDescentBarrier.lean` contains this proof and the elementary divisor
bound. It compiled with exit status zero under the pinned Lean 4.33.1 and
Mathlib toolchain. The complete command, source hash, pins, and raw output
are in `ScalingDescentBarrier.receipt.json`. Its only axioms are `propext`,
`Classical.choice`, and `Quot.sound`.

## The distinct factor-two cases

When `m` is odd, `tau(2*m)=2*tau(m)`, so any obstruction does transfer:
`tau(m)>k+2` implies `tau(2*m)>2*k+2`.
When `m` is even, the transfer can fail. For example,

\[
\tau(56)=8>4+2,\qquad\tau(112)=10=2\cdot4+2.
\]

More generally, if `m=2^a` and `k=a-2`, every `a>=4` gives
`tau(m)=a+1>k+2` but `tau(2*m)=a+2<=2*k+2`.
Consequently, a full descent proof would have to show that a suitable
obstruction at the smaller endpoint is odd, or use a new transformation
that does not simply multiply the predecessor and shift.

## Endpoint countermodel to deriving the whole smaller budget

The exact finite endpoint `n=120` gives a stronger countermodel than failure
of one selected obstruction:

- Every even predecessor `m<120` satisfies `m+tau(m)<=122`.
- The endpoint `60` fails its complete budget: its unique failing
  predecessor is `m=56`, with `56+tau(56)=64>62`.
- The only failing predecessors at `120` are `117` and `119`, each with
  `m+tau(m)=123`.

Hence the full family of even-predecessor budgets at `120` does not imply
the full budget at `60`. This does not say that `120` is a witness; it is
not one. It specifically refutes that proposed logical descent step.

`DescentBarrier.lean` proves these exact finite facts by kernel-reducible
`decide`. It compiled with exit status zero under the same pinned toolchain;
the command, source hash, pins, and raw output appear in
`DescentBarrier.receipt.json`. Its only axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The earlier timeout receipt is retained
as a diagnostic of an earlier source snapshot: adding the modern `module`
header avoids loading legacy private/server import metadata.

## Consequence for the full problem

Minimality of a hypothetical witness does not, on its own, supply a
divisor-count obstruction that survives rescaling. These countermodels rule
out general transfer rules. They do not rule out descent that uses the much
stronger arithmetic constraints of an actual witness, nor certificates
whose selected divisors or shifts grow with the endpoint.

The finite-library divisor limitation is investigated independently in the
`local-boundary` directory. That result and these scaling countermodels
remove two particular routes; neither yields the full result.
