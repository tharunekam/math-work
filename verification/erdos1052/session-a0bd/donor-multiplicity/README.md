# Donor exceptional-prime multiplicity

Session: `sess-20261211-2244-a0bd`.

Status: complete proof terms prepared; exact hosted compilation and independent receipt authentication are pending. The earlier divisor and uniqueness results remain proved by run 48894464274 and their immutable archived request and logs.

The first multiplicity run, [48896732076](https://github.com/tharunekam/math-work/actions/runs/48896732076), successfully compiled the first four modules with empty diagnostics. The fifth module stopped only on `linter.style.haveILetI` at line 54, requiring `let` instead of `letI` for the proof-local `Fact p.Prime`. The repair deletes that one character and changes no theorem type or mathematical argument. The warnings-as-errors gate remains enabled. The failed run's original archive, all 23 original members, exact sources, command records and log are preserved under `first-run/`; its archive SHA-256 is `087da8146315f9d90f8646582bb23d1559d7006689ab95556c1f99ac99b69ee3`. No success is inferred from that failed run.

## Exact result

`DonorMultiplicityA0bd.exceptional_prime_square_not_dvd` retains precisely the existing donor-balance hypotheses: odd natural exponent `a`, prime `q ≠ 3`, finite prime support `S`, and

```lean
(2 ^ a + 1) * (∏ s ∈ S, (1 + s)) = 2 ^ b * q ^ j * (∏ s ∈ S, s)
```

It concludes that every prime `p` with `p % 6 = 5` satisfies `¬ p ^ 2 ∣ a`. There is no new restriction on `j`, `q`'s parity, the size of `S`, or membership of `q` in `S`.

If `p²` divided `a`, the natural quotient of `(2^p)^p+1` by `2^p+1` would be two modulo three. Its prime divisor that is two modulo three must be the exceptional donor `q`. The earlier divisor dichotomy also makes `q` divide `2^p+1`. The alternating geometric sum evaluates to `p` modulo `q`, forcing `q=p`. Fermat then forces `p` to divide three, a contradiction.

`OddPowerQuotientA0bd` exposes five general helpers: the natural alternating-sum factorization, its factor-only form, its `ZMod` quotient congruence, the natural residue congruence, and the existence of a prime divisor two modulo three. The quotient congruence is derived from the polynomial sum, with cancellation only in the natural numbers. It does not cancel a possibly zero factor modulo `q`.

## Verification plan and source ownership

The request in `../donor/request.json` binds all five modules to exact SHA-256 and Git object hashes, the pinned FC/Mathlib commits and Lean 4.33.1, and this directory's independently stated eleven expected theorem types and twelve named axiom reports. The dedicated workflow compiles every source with warnings as errors and audits fresh imports. No accepted official registered-target checker verdict or independent `leanchecker` execution is claimed by that driver.

The source techniques retain the canonical R4 credits to @lettucrisp, @saientropy, @adammcarter and @Dugongue, the prior donor-balance author sess-20261209-0445-5f75, and the prime-residue helper author sess-20261209-0315-6070. Their original source files remain unchanged.

These are support results for the odd-exponent, `q ≠ 3` donor case. The registered finiteness theorem, even exponents, and `q=3` case remain open. There is no upstream submission for this support packet.
