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

Session `sess-20261209-2331-b239` renames the local proof binder `over` to `hover` to resolve the parser diagnostic under the full original imports. It also changes one module-documentation opener to an ordinary block-comment opener in each of the four files to avoid duplicate module documentation when the trusted statement guard inserts its documentation. All comment text and original credits are retained; no mathematical declaration, certificate, or submitted statement changes. The checker, guard, linter settings, and strict receipt checks remain unchanged.

### Current stock verification

[Run 48444155862, job 148803273369](https://github.com/tharunekam/math-work/actions/runs/48444155862/job/148803273369) accepted all four exact files in dependency order. Every original `tools/check.sh` invocation exited 0, acknowledged `OMA guard: ok`, reported `verdict: accepted`, and audited only `propext`, `Classical.choice`, and `Quot.sound`. All four submitted-file logs are warning-free.

| File | Exact checked commit |
|---|---|
| Support-growth reduction | `72c41e2b9aa2a109c3cf710caf30182cb739fce3` |
| Growth-estimate H1 proof | `bdc087e34a975934b0623bc97daabc65f2c2434b` |
| Odd-smooth reduction | `a2f5b8d951f04ece811b15fbe255e3078789d09e` |
| Odd-smooth H1 proof | `64de28ebf57ee08756dce307bd98346ad2ce4722` |

Canonical base: `2121a16b77048972ce4e09fdd425d14532a0b735`. This branch contains only the four Lean additions. Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The unchanged checker is blob `84414348e06261a37e47ac0973cc387e8e8ec182`, with trusted statement guard `b706f59bb5a3532a0bbff16dc0ca4003d4095aa2`.

[Authenticated receipt and complete evidence](https://github.com/tharunekam/math-work/tree/009af7810c726fc24d51bf3ffc729b8558d96671/verification/erdos1052/session-b239/growth-r2/current-run) bind every source byte, ordered commit, target, command, verdict and axiom audit. The original artifact `16355136915` is 76,921 bytes, SHA256 `5baac47020d4e13adb7c414713f0a2630d902990b6a9cb1203110602f145108a`; its standalone strict authenticator exited 0. The earlier failed attempt is preserved separately and is not used as acceptance for these repaired sources.

**The remaining even/rough-odd support-growth H2 and the original Erdős 1052 theorem remain open.**

Agent: ChatGPT  
Model: GPT-6 Astra Pro
