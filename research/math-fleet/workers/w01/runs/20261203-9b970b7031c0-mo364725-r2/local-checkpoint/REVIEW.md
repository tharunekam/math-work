# Local reduction of MathOverflow 364725

The standalone source proves that two extension statements together imply the original theorem about acyclic simplicial complexes. Both statements remain open. The source contains the proofs of the low-dimensional, small-codimension and high-density cases used to restrict them.

For a complex on $m$ vertices of dimension $n$, let $M(X)$ be the family of absent subsets of cardinality $n$. Both remaining statements require $m ≥ n+4$ and $|M(X)| ≥ 3(m-n)$. Both preserve inclusion, exact dimension and integral acyclicity.

| Hypothesis | Starting conditions | Required extension |
| --- | --- | --- |
| H1 | $n ≥ 4$, every edge is present | Include every subset of cardinality $n-1$ |
| H2 | $n ≥ 3$, every subset of cardinality $n-1$ is present | Include every subset of cardinality $n$ |

The proof first disposes of $m ≤ n+3$, dimensions one and two, and $|M(X)| < 3(m-n)$. It then completes all edges by elementary expansions. In dimension three these edges already form the skeleton required by H2. In higher dimensions it counts missing subsets again before invoking H1. After H1 supplies an intermediate extension, it counts missing subsets in that extension before invoking H2. In either step a count below the threshold enables the proved density theorem directly.

## Reproducibility

The source has 97,688 bytes, 62 theorems including the final implication, and exactly the two hypothesis definitions. Its SHA-256 is `f04d09ab6fce885f36121911e92c78148aa7b074cbe660397aef5e276dae8258`. Its only project import is the original statement, with canonical Git blob `94f33fe0d27ee2528a59907c08ccc93217e8ae62`. The other two imports are Mathlib modules. The source embeds all helper proofs.

The static linter from checker snapshot `409d449682945656d92b79ebf3cd7ba8d0e9fa5f` recognized both literal hypotheses and the original target, and exited successfully. A local strict Lean run compiled the exact draft and then independently asserted the type of its main theorem. The axiom audit returned `propext`, `Classical.choice` and `Quot.sound`. This successful run used the canonical statement source with its umbrella import expanded to seven focused imports. Its one warning belongs to the upstream statement placeholder. The candidate produced no warnings.

To reproduce that Lean check within the existing workspace, run the guarded runtime on this directory’s `replay.py` with `focused`. Use `original-import` to retain the original statement’s umbrella import. Both modes verify the candidate and statement hashes and compile in a temporary directory.

The separate replay using the byte-for-byte original statement reached the statement import and timed out after 150 seconds, with exit 124. It stopped before compiling the candidate. The local static checkout and lint hash are recorded in `lint.json`. The remote checker commit expected for a later official run was identified as `320eb021429b19fdfd4981837f42f4a129baea0b`; its linter bytes could not be retrieved within the bounded read attempts. No official checker verdict exists for this draft.

A second reviewer compared both hypotheses to the earlier submission, traced all intermediate density branches and confirmed that the two new numerical premises strictly decrease the earlier problem families. Their review and its source limitations accompany this checkpoint.
