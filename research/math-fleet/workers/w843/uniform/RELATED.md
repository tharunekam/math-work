# Analytic bounds and independent formal work

The registered asymptotic question asks for the exponent 1 plus every fixed positive epsilon. A logarithmic improvement at exponent 2 still leaves the range of exponents below 2 unresolved.

H. J. van Veen's `30k30/scholia` at `b072c89c3edac06521868e32cc15b2bc91bd8533` contains an earlier formalization of the little-o transfer from the uniform Jacobsthal estimate. An independent conditional transfer also appears in `AItoBit/erdos-687-quantitative-bound` (verified commit `7dbff96096532d1cd3bb2e23a506e9185ecb62cd`, Lean 4.35.0-rc2). W843's pinned-toolchain adapter is independent implementation of that known deduction: its scale is `(x / log x)^2`. Its abstract Jacobsthal hypothesis is explicit.

On 4 December 2026, Rahil Banthia released a sharper bound with denominator `(log x)^(2+1/8)`, with a full Lean 4.34.1 version and a separate Palomar Lean 4.35.0-rc2 port. Their bounds and attribution are documented at https://github.com/anotb/erdos-687-log-gain and in https://github.com/google-deepmind/formal-conjectures/pull/9283. Both use additional analytic sieve results. These references are external to the pinned W843 imports.

The finite weighted certificates and the forced two-survivor argument at 73 are a separate finite computation.
