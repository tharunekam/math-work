# Nine small-prime supports on the 53791 arm

On the repeated-41 branch of Erdős 1052, assume the ordinary support contains 53791 and omits 41983. The previous mathematical derivation and independent integer and rational replays are in [the branch packet](../../../../research/erdos1052/prime41-tail/support-continuations-2119/53791.md).

The finite catalogue has 305 entries through one trillion. The decision tree splits on membership of ordinary primes through one billion. It has 69 binary splits, 18 leaves exceeding the Euler product bound, 43 leaves with insufficient remaining reciprocal mass, and nine surviving leaves. Every surviving leaf contains the nine additional primes
$$
107581, 131071, 166783, 215161, 262111, 524287, 1048573, 4194271, 10747903.
$$
The nine leaves are necessary possibilities. Existence of numbers realizing any particular leaf is open.

## Lean statements

| Statement | Mathematical content |
| --- | --- |
| `Tree.classifies` | Every true support survives a checked split under its closure and exclusion rules. At a kept leaf its whole low mask is fixed. |
| `Instance.tree_checked` and `Instance.decoded_patterns` | The actual 139-node tree passes all transition and arithmetic checks, and its nine outputs decode to the published prime lists. |
| `Instance.numerical_of_rules` | The physical Euler witness and the concrete mask implications force the true low support into those nine rows. |
| `Instance.successor_factorization` and `Instance.supplierLaws_of_divisibility` | The 305 successor factorizations and ordinary unique-supplier divisibility laws supply the direct rules on catalogue indices. |
| `Tail.unrounded` and `physical_of_partition` | An actual finite chain partition, sorted distinct pure boundary exponents, charged small anchors, two exceptional prime-power lower bounds and the Euler identity give the unrounded tail estimate and hence every pruning inequality. |
| `Catalogue.coverage_of_sieve` | From primality and the physical smaller-factor law, strong induction gives catalogue inclusion when the bounded product tests have passed. |

The namespaces above are relative to `Erdos1052.Support53791`. The tail cutoff is $C=10^{12}$. For $m$ available catalogue vertices the upper bound on reciprocal mass of the larger vertices is $2m/(C-1)+64/C+164/(40\cdot41^8)$. The proof applies a single ceiling after summing the tail. The generic tree then splits on the actual presence of a prime and never assumes that an unresolved leaf has a witness.

## Reproduction

The [request](request.json) fixes the SHA-256 digest of each individual Lean input in [the source archive](native-inputs.zip), grouped in dependency order. The runner authenticates the inputs, uses Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, compiles the modules and invokes `leanchecker` on the resulting objects. Each group has explicit statements for the axiom audit. From the root of the pinned research checkout, with that Lean release on PATH, run

```sh
GITHUB_SHA="$(git rev-parse HEAD)" python3 verification/erdos1052/prime41-tail/finite-classification-4763/run-native.py
```

The numerical catalogue replay re-enumerates 5,072 distinct candidate forms above the small-prime cutoff. It verifies 4,777 nontrivial proper divisors and the other 295 catalogue positions. Reproduction uses only Python's standard library.

```sh
python3 verification/erdos1052/prime41-tail/finite-classification-4763/generate-catalogue.py \
  research/erdos1052/prime41-tail/source-certificate.json /tmp/erdos1052-catalogue
```

The swarm ledger records which concrete kernel runs have finished and which hosted replays remain pending. The registered uniform upper bound on the binary exponent is a separate open theorem.

## Local verification and remaining integration

Lean 4.33.1 accepted the full 139-node finite tree, its decoded outputs, the physical implication conditional on the mask rules, and all 305 numerical successor factorizations. The [tail receipt](tail-native-receipt.json) gives the exact commands and exit status for separate kernel replay and an audit of five declarations. The audited tail declarations use only `propext` and `Quot.sound`.

The 305 supplier-exclusion table entries passed the Lean executable calculation. The [portable kernel checkpoint](supplier-checkpoint.tar.gz) lists precisely which entries also have a local kernel proof. The remaining concrete table proofs and their assembly into `Instance.supplierRules` are a separate task. Local Lean accepted the catalogue bands for binary exponents 16 through 40. The full source packet contains the remaining bands for exponents 1 through 15 and their final assembly. The [51-module hosted run](https://github.com/tharunekam/math-work/actions/runs/48183525817) was requested to replay the complete frozen input. A queued job does not certify its inputs.

The [valuation bounds and exact dual certificates](../../../../research/erdos1052/prime41-tail/support-valuations-4763/README.md) give an additional consequence of the classified rows. They can be verified independently of the hosted Lean job.
