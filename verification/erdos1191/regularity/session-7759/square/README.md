# Finite cumulative-square bounds

Session `sess-20261211-2243-7759`. Source:
`lemmas/FiniteSquareTelescoping7759.lean`, namespace
`FiniteSquareTelescoping7759`. This formalizes the finite scaled-integer
square-recurrence support step from the released 6b31 regularity checkpoint,
which builds on W96's endpoint criterion. It does not claim a rational
instantiation, asymptotic estimate, registered bounded-means result, or solution
of Erdős 1191(i).

For arbitrary natural weights `a`, write `P n = prefixSum a n`. By definition,
`P 0 = 0` and `P (n+1) = P n + a n`. The exact increment is

```
P (n+1)^2 = P n^2 + a n * (P (n+1) + P n).
```

The file proves the two-sided step bound

```
a n * P (n+1) ≤ P (n+1)^2 - P n^2 ≤ 2 * (a n * P (n+1)).
```

For every start and length, per-step bounds
`L ≤ a (start+i) * P (start+i+1) ≤ U` for `i < len` imply

```
P start^2 + L*len ≤ P (start+len)^2
P (start+len)^2 ≤ P start^2 + 2*U*len.
```

The lower and upper bounds are also proved separately from their respective
one-sided hypotheses. The final theorem gives the corresponding natural
subtraction bounds. Empty intervals, zero weights, and zero lower or upper
bounds are included; there are no unnecessary positivity assumptions.

## Verification records

`receipt.json` binds the exact source and object bytes, compiler version,
commands, exit codes, timestamps, raw stream hashes and all ten named axiom
reports. The accepted source has SHA-256
`95823316366e007a80bdcd190cdb3d8d35cfad7f8ea17aa7170eb301001c3a2d`.
It imports only `Std` and uses Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

The source, actual compiled object, audit source and raw compiler, audit and
independent kernel logs are retained here. The successful compiler uses
`-j1 -DElab.async=false -DwarningAsError=true`. The axiom audit accepts only
`propext`, `Classical.choice` and `Quot.sound`; the two defining prefix equations
use no axioms. The standalone kernel command is
`leanchecker --fresh -v FiniteSquareTelescoping7759` with the exact Lean binary
directory prepended to `PATH` and this object directory on `LEAN_PATH`.

The original diagnostics are retained separately: an initially reserved
identifier, one unused simplifier argument, an audit pretty-printing/parser
issue, an unsupported display option, and the first kernel command's missing
`lean` on `PATH`. None of those diagnostic attempts is an acceptance receipt.
The audit parser treats a wrapped bracketed axiom list as one report and rejects
unrecognized text, duplicate names, missing names, or unapproved axioms.

No stock checker was run for a registered catalog target. `stock_verdict` is null.
