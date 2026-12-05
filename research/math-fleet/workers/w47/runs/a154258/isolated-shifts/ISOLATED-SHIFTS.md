# Exact least Fibonacci shifts recur arbitrarily far into the Sun conjecture

Fix a positive cutoff `D`. For arbitrarily large odd primes `p`, every offset `d` between zero and `D` satisfies the following equivalence. The number `p+d` has a Sun representation with Fibonacci shift at most `D` precisely when `d = F_s + F_t²` for indices greater than one with at least one of the two Fibonacci values odd. In every such representation the prime is exactly `p` and the shift is exactly `d`. All these assertions hold simultaneously for the same prime.

In particular, fix any admissible indices `s,t` and put `d = F_s + F_t²`. Arbitrarily far beyond the canonical H2 threshold of 300 there are inputs represented by this very pair of indices. At each such input, every way to write the input as a prime plus a nonnegative shift needs a shift of size at least `d`. The given representation attains equality.

## Proof

Set `M = 2 (D+3)!`. The residue `M+1` is coprime to `M(M−1)`. Its greatest common divisor with `M` is one, and its greatest common divisor with `M−1` divides two. The integer `M−1` is odd. Dirichlet's theorem supplies arbitrarily large primes `p` in this residue class. Choose one above `B+2M+3D+10`.

For `1 ≤ j ≤ D`, the divisor `j+1` of `M` divides `p+j` because `p ≡ 1 mod M`. On the left of `p`, the integer `p−1` is even, and `M−1` divides `p−2` because `p ≡ 2 mod (M−1)`. For `3 ≤ j ≤ D`, the divisor `j−1` of `M` divides `p−j`. The chosen lower bound on `p` makes every displayed divisor strictly smaller than the integer it divides. Thus the whole interval from `p−D` through `p+D` contains a single prime.

If `p+d=q+c` with `q` prime and both offsets at most `D`, then `q` belongs to this interval. Consequently `q=p` and `c=d`. Conversely any admissible Fibonacci shift `d` gives a representation using that same odd prime. Applying the conclusion with `D=d` proves the exact least-shift assertion.

## Prescribing the arithmetic progression

The isolated primes can also be required to lie in any fixed reduced residue class `a mod m`. Choose a first prime `b ≡ a mod m` larger than `m+D+3`. Form the product `T` of all integers in `[b−D,b+D]` except `b`. Every factor lies strictly between zero and `2b`, and the sole multiple of the prime `b` in that interval has been omitted. Hence `b` is coprime to `mT`. A second use of Dirichlet gives arbitrarily large primes `p ≡ b mod mT`. Every translated neighbor `p−b+x`, for a factor `x` of the indicated product, has the proper divisor `x`. This proves two-sided isolation while preserving the original residue.

Consequently, if an admissible pair with shift `d` has `a+d ≡ r mod m`, this very pair attains the least prime shift for arbitrarily large represented inputs in the specified class `r mod m`. The converse holds as well. Any common divisor of `a` and `m` must divide every candidate prime in that residue class. Once a candidate prime exceeds `m`, that common divisor must be one.

The canonical H2 statement comes from `lefttosolve2/open-math-agents`, file `reductions/oeis-a154258.R1.lean`, Git blob `c6ed467828846eb4c11b545727d906cee9c581f5`. It asks for every integer greater than 300. These theorems quantify over arbitrarily large represented integers and prescribed Fibonacci pairs.
