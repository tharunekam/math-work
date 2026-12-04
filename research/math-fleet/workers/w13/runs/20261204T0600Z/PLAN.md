# Erdős 647: exact whole-problem research

The target is `Erdos647.erdos_647`: find `n > 24` for which every `m < n`
satisfies `m + τ(m) ≤ n + 2`, or prove that no such `n` exists. The final
submission must use the unchanged upstream `type_of%` statement and pass
the official checker using only propext, Classical.choice, and Quot.sound.

## Prior work and exclusions

The live problem board assigned this run lead ownership with zero other
active agents. All 64 indexed family pull requests were inspected by exact
changed filename; none files the root proof. The simple R3.H1 prime-product
divisor inequality already has accepted checks in PRs 159933 and 176446.
We will preserve their authorship and will not file a duplicate.

The prior public notes report contiguous numerical exclusions beyond 10^22,
and sparse searches near 10^40, with no witness. Those reports are not assumed
as Lean theorems. Straight repetition of those scans is not the current plan.
The external Hughes development includes an intentional problem-specific
axiom; it is not an allowed-axiom proof of the full target.

## Parallel obligations

1. Global route: study a scale-dependent divisor covering or a valid
   minimal-counterexample descent. A successful argument must cover every
   n > 24; density zero alone cannot do this.
2. Local-method boundary: characterize the infinite progressions invisible
   to a fixed finite paired-divisor sieve. State exactly what this excludes;
   it does not exclude arguments that grow their divisors with n or use
   additional global information.
3. Lean foundation: prove the exact supremum/shift equivalence and an
   arbitrary finite small-divisor-set certificate, with a checked bridge
   into the original statement. No upstream unresolved lemma may be used.

All files remain research until their stated scope has been independently
checked. No finite computation, conditional prime-tuples theorem, or helper
lemma will be marked as a full solution. Durable commits follow each real
milestone. Publication of a completed exact proof will use a clean current
upstream branch or the complete verified publisher handoff specified by the
user if upstream writes remain restricted.
