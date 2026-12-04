# Signed gate substitution and local CNF assembly

This new, **uncompiled** Lean source supplies eleven theorem bodies for a missing
layer between the primitive adder schemas and their use with signed literals.
It imports the exact `CounterGates35Review` source that compiled in the genuine
bridge V3 run and yielded six allowed-axiom reports. This packet supplies no new
kernel verdict.

## Proved-source scope

The source transports a variable placeholder to an arbitrary signed literal.
Positive template occurrences use that literal; negative occurrences complement
its polarity. Literal, clause, and complete CNF evaluation commute with this
substitution. There is no injectivity assumption, so repeated variables,
complemented inputs, and repeated literal occurrences remain valid.

The instantiated half/full schemas characterize their sum and carry bits using
the already checked primitive gate lemmas. A finite list of gates is assembled
with actual `Std.Sat.CNF.append`. Its satisfaction is equivalent to satisfaction
of every gate formula, and therefore implies every local gate's arithmetic
equation. This does not establish weighted telescoping, fresh-output extension,
binary output uniqueness, or the arithmetic constraints of all 21 saved networks.

## Exact saved example

The example is gate 129, the first gate in `q0_axis0`, at one-based base-CNF rows
62,339–62,352. Its inputs are `[-3125, -3124, -3124]`; its sum and carry outputs
are 9,409 and 9,410. All fourteen rows are copied literally, including duplicate
clauses, repeated literals, and tautological clauses.

The new source proves the literal row array equals the corresponding substituted
full-adder schema. Its resulting characterization is:

```text
the fourteen clauses hold iff
  assignment(9409) = not assignment(3125), and
  assignment(9410) = not assignment(3124).
```

The natural-number arithmetic consequence preserves the repeated input:

```text
bit(not x3125) + 2 * bit(not x3124) = bit(x9409) + 2 * bit(x9410).
```

The available saved file `c3333-direct-rup-witnesses/base.cnf` is a stronger
296,256-clause formula with 18,642 variables, SHA-256
`b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906`.
Its first 75,228 clauses, with the original 11,258-variable header, reproduce the
audited base hash
`b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de` exactly.
The selected row interval lies within that verified prefix. `concrete-gate.json`
records both identities; `concrete-gate.cnf` contains just the fourteen rows.

## Genuine dependency status

The imported primitive source has SHA-256
`67fd6a5e06be07460ffdb38485f6a6ad1313b53b7ae14386c64ba641a106a374`.
Bridge V3 run 47259166210 compiled that exact module and reported all six of its
declarations using only the permitted axioms. Its complete request failed later;
the partial audit contained 149 allowed reports. The genuine receipt is 52,274
bytes, SHA-256
`5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2`.

The copied older network discussion is explicitly historical: its statement that
the primitive source was uncompiled has been superseded by that exact observed
run. The older files themselves remain unchanged. The new signed-assembly source
has not been executed by Lean and needs its own compile and axiom audit.

## Review and reproduction

```sh
python3 -B c3333-signed-gate-assembly-review/verify_static.py --check-manifest
```

The checker validates source hashes, the eleven theorem/report inventory,
prohibited-token policy, dependency evidence, concrete literal rows, source
prefix identity, and package bindings. It does not run Lean, a SAT solver, the
network builder, or any remote operation. No physical input interpretation,
complete 1,054-gate clause identity, auxiliary extension, finite refutation, or
official target conclusion is claimed. The running hosted V4 packet is untouched.
