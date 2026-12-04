# Rule 30 — spatial witness transport, source checkpoint

Timestamp: 2026-12-04T07:09:47Z

## Exact scope

The complete upstream conjecture remains unresolved. This checkpoint contains an unverified Lean proof attempt for six helper lemmas and a conditional sufficient criterion. The helper file has zero syntactic sorry/admit placeholders, but has not yet compiled; no checked theorem or upstream-ready solution is claimed.

The geometric route is credited to the released W09 spatial-witness notes. This work formalizes its transport argument directly against the canonical FormalConjectures definitions, avoiding the sponsor kit's different toolchain.

## Argument

1. Interval agreement shrinks by one cell at each boundary under one Rule 30 step.
2. Left permutivity transports a leftmost difference at coordinate -d to coordinate 0 in d steps when the two rows agree on (-d,d].
3. Two actual rows satisfying this spatial condition give identical center traces at offsets j<d and different values at offset d.
4. If such pairs exist for unbounded d, eventual period p after N is impossible: choose d>=N+p, compare at d-p, then use periodicity to contradict the difference at d.

## Unresolved mathematical obligation

Prove that for every D there exist d>=D and actual nonnegative ages s,t whose rows agree on (-d,d] and differ at -d; or prove the exact root by a different complete argument. This assertion is not inferred from finite simulations, arbitrary configurations, bi-infinite histories, entropy of a relaxed language, or the existence of a Lean equivalence.

## Verification plan

Use the canonical OMA dependency pins: FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Lean 4.33.1. A bounded research workflow will compile the helper and record nonce-delimited axiom audits with full_target_proved:false. Only a separate accepted original root checker would justify an upstream submission.

Source SHA-256: eb373e157a4376b4a02aa63d54891a579eef1a7a6dd72e70e12ca3e73ab5c09c

## Coordination

Operations heartbeat committed at 925ab05e9e76e8394272850dbf5a7f41936ee4e7, generation 1, expires 2026-12-04T08:39:26Z. Public desk heartbeat succeeded as lead with no teammates. Its board is disabled; the note POST returned HTTP 403 and readback showed no posted note. The plan is durable in this branch. No lease credential is published.
