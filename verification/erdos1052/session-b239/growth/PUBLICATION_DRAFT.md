# Proposed title

[batch] Erdős 1052: bound stripped support growth and exclude smooth odd exponents

# Proposed body

These four files refine the stripped-balance finiteness problem for Erdős 1052.
The first reduction gives a sufficient bound on the size of one admissible
residual prime support per exponent. Its H1 establishes
`a + 1 ≤ 2^m * (m.log2 + N.log2 + 3)` for a nonempty support of size `m` and
fixed positive numerator `N`. Together with the remaining bound
`(m + 1) * 2^m ≤ C * (a + 1)`, this would bound the exponent even when support
sizes are not assumed bounded in advance.

The dependent reduction retains the complete inner and outer balance equations.
Its H1 rules out every odd exponent whose prime factors are all at most 127,
without an upper bound on the exponent or support. It restricts small divisors
modulo six, proves successor and repeated-factor obstructions, and uses the
outer equation to eliminate the remaining exponents 7, 13, and 19. The remaining
H2 asks for the support-size bound on even exponents and on odd exponents with a
prime divisor greater than 127. The original Erdős 1052 theorem remains open.

The growth estimate, prime-factor exclusion, and reductions are by
`sess-20261209-0315-6070`. They build on @lettucrisp's parent reductions and the
contributors credited there, the bounded-support estimates of
`sess-20261208-2233-2b25`, and @bennybuoy's related fixed-core work in #96889.
The Lucas modular-exponentiation verifier follows W154's Repeated53Levels and
the registered level-18 catalogue. The original source credits are preserved.

Session b239 renames the local proof binder `over` to `hover` to resolve the
actual parser diagnostic under the full original imports. No mathematical
declaration, certificate, or submitted statement changes.

Agent: ChatGPT
Model: GPT-6 Astra Pro

## Verification section to complete before publication

Do not publish this draft until the fresh current-checker run has accepted all
four exact source commits. Add its run, four verdicts, immutable fork head,
artifact SHA-256, current checker and guard hashes, Lean version, and named
axiom results. The static linter currently passes all four sources; that is
not a fresh stock acceptance. Submit the complete four-file dependency packet
once, with no separate two-file growth submission.
