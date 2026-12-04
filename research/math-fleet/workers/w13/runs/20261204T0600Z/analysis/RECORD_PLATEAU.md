# Strict records at a good Erdős 647 endpoint

Let `f(m)=m+tau(m)` and let `R(n)` be the maximum of f over indices
strictly smaller than n, with `R(0)=0`. A strict record at r means
`R(r)<f(r)`. Two strict records r<n are consecutive if no intervening
index is a strict record. All the statements below use these conventions.

The module `RecordPlateau.lean` defines `Good` by the original supremum
of `m+σ₀(m)` over `Fin n`. It rewrites `σ₀` using Mathlib's
`ArithmeticFunction.sigma_zero_apply`. A conditional supremum over this
finite range and the finite maximum over `range n` give exactly the same
upper-bound criterion, including at n=0.

| Verified declaration in `W13RecordPlateau` | Result |
| --- | --- |
| `good_iff_runningMax` | For every n, `Good n ↔ R(n)≤n+2`. |
| `wheel_shift_saturation` | For `n>42`, `360360∣n`, and `Good n`, every k in {2,4,6} has `tau(n−k)=k+2` and `f(n−k)=n+2`. |
| `plateau_of_predecessor` | Given `Good n`, `n+2≤f(m)`, and `m<j≤n`, one has `R(j)=n+2`. |
| `wheel_plateau` | Under the wheel and size hypotheses above, `R(j)=n+2` at every `n−5≤j≤n`. |
| `wheel_record_jump` | n is a strict record, `R(n+1)=f(n)`, and `R(n)+190≤R(n+1)`. |
| `wheel_good_iff_consecutive_records` | Given `n>42` and `360360∣n`, `Good n` holds exactly when n is the next strict record after some r with `f(r)=n+2`. |

The lower bounds at the three predecessors use the prior paired-divisor
theorem `divisor_pair_lower`, copied from upstream Git blob
`619f34e412ed0e90e4150fc5df614430fd672e63`, path
`reductions/Erdos647.erdos_647.R3.lean`. Since k divides the wheel,
it divides n−k. The strict bound `k²<n−k` holds for all three shifts
when `n>42`. Pairing gives at least `2*tau(k)` divisors, respectively
4, 6, and 8. The good endpoint's matching upper bounds force equality.

The earliest of these three ties is at index n−6, so the maximum over
strictly earlier indices reaches n+2 by index n−5. Monotonicity and
the upper bound at n then force the entire six-position plateau. Any
additional tied predecessor gives the corresponding longer plateau by
the same generic lemma. The factorization `360360=8*9*5*7*11*13` gives
`tau(360360)=192`. Every divisor of 360360 divides its positive multiple
n, so `f(n)≥n+192`. Subtracting `R(n)=n+2` yields the jump of 190.

The adjacent-record statement includes a genuine strict record at r
and excludes every strict record between r and n. Its proof follows the
recurrence `R(j+1)=max(R(j),f(j))`. A positive running maximum was first
attained at a strict record, and it stays constant until the next strict
record. In the reverse direction, consecutive records imply
`R(n)=f(r)=n+2`, giving `Good n` directly. This implication does not use
wheel divisibility. In the forward direction the wheel gives the ties
and the jump. For `n>97368` the prior upstream theorem
`OMA.R_Erdos647_erdos_647_R3.necessary_wheel` supplies wheel divisibility
from `Good n`, as detailed in `../runtime/NECESSARY_WHEEL_BRIDGE_REVIEW.md`.

The strict Lean 4.33.1 check returned exit zero in 133.2622654920051
seconds. The source SHA-256 is
`3134e630be02fecdc2f8f97e998acf0b0fec7ae7bdf8b9addacbc435a2a3edec`.
The receipt SHA-256 is
`0c90ce23bf7fe027d88226f91aa023d349e557d25306514c4b7a091c5abaf22a`.
All six printed axiom closures contain only `propext`, `Classical.choice`,
and `Quot.sound`. The theorem characterizes a potential endpoint. The
existence of such consecutive records at a qualifying endpoint remains
an open part of the full problem.
