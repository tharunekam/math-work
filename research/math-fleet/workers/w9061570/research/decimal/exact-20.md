# All twenty-digit inputs

The six disjoint first-prime ranges cover every twenty-digit candidate for the decimal factorization fixed point. The exhaustive cofactor-window proof is in `exact-19.md`, with its original executable at math-work Git blob b61a338c7abcc2c1c4693443c7848db6ad708215. The twenty-digit implementation also treats omitted eight-digit nonterminal primes explicitly.

A nonterminal prime p≥10^7 needs at least nine digits in its block, and the following prime likewise needs at least nine. With no preceding block, the only two prime factors would include a repeated one, giving N≥p³≥10^21; the all-singleton case was already excluded. Otherwise a twenty-digit word therefore consists of exactly one two-digit preceding block and these two nine-digit blocks. Both large exponents equal one by the same cubic bound. The leading prime is 3 or 7 because N ends in 1, and its exponent e is one digit. Write P=p₀^e, C=10p₀+e, X=10^8. The exact crossing is

    (Pp−10)q = A p+B,   A=100X,   B=100CX²+10X+1.

The place-width bounds give 100C<P<10000(C+1). Both p and q have eight digits and q>p. Imposing q<X gives p>(B+10X)/(PX−A) and q>p gives p(Pp−10)<Ap+B. The latter eventually fails and remains false, equivalently because q=(Ap+B)/(Pp−10) decreases. Divisibility by Pp−10 of PB+10A is a necessary prefilter, followed by the original quotient test, primality tests, and complete parsing. All smaller nonterminal primes are covered by the original window DFS. The terminal exponent uses one digit by the rank bound and the maximum decimal room.

The six completed rows visited 3729169261 prefix states, recognized 3679084859 empty windows, inspected 80034260 integer cofactors and made 685737 terminal non-singleton tests. The new eight-digit crossing examined 32229956 candidate middle factors. No equality survived. Together with the prior exhaustive search below 10^19, any fixed point n≥2 has at least 21 digits. These are ordinary executable checks, not a declaration in the original Lean kernel.

Run `node decimal_window.mjs --digits 20` for all ranges; use `--digits 20 LOW HIGH` for one prime range. The computations only require standard JavaScript BigInt. The exact row totals are recorded in `exact-20.json`.
