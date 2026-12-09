# Least exponents over the real numbers

For every integer shift $z$, the closed interval $[1-2^{-761},100006/100000]$ first contains $2^z41^v$ at the positive exponent $v=1,047,649$. The shift is $-5,612,834$. It first contains $2^z5\cdot41^v$ at the nonnegative exponent $v=806,816$, with shift $-4,322,561$. Both witnesses exceed $100005/100000$ and lie strictly below the upper endpoint. For the first family, $v=0$ would admit the value one.

The two `IsLeast` declarations, two all-shifts exclusions and two strict witnesses use Mathlib’s real-number order and integer powers. The proof splits the signed shift into its two possible signs and clears strictly positive denominators. It then invokes the earlier exact integer window results. All six declarations compiled strictly with the pinned Lean and Mathlib, and the stock independent checker accepted the resulting object. [Exact commands and digests](real-shift-receipt.json) · [Six named axiom reports](real-shift-axioms.txt).

To rebuild, run `bash replay-real.sh /absolute/path/to/pinned/mathlib` with the official Lean 4.33.1 release on PATH and the Mathlib cache installed for `Mathlib.Data.Real.Basic`.

The [full real-shift receipt](real-shift-full-receipt.json) records the strict compiler (6.364 seconds), separate `leanchecker` (6.688 seconds) and exact predecessor objects. The [generic logarithm transfer](Prime41LogEnclosuresBridge.lean) proves that two integer power comparisons imply a real base-two logarithm enclosure at any scale. That generic result also has its own [pinned compiler and kernel receipt](generic-bridge-receipt.json).
