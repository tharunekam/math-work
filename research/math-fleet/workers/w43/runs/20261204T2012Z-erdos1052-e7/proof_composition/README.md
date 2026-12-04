# Bounded Row6 proof composition

This directory contains a small proof generator for the original Row6 Boolean
checker from [the primary v6 source](https://zenodo.org/records/24734755). It is
engineering infrastructure for checking a certificate in pieces. The included
example is the same twelve-node `c5e2` subtree already checked in worker w36;
it is not a certificate for the exponent-7 target.

## Proof boundary

`Row6ProofComposition.lean` proves two general lemmas directly from the
unchanged checker definition. An advance node follows from its local Boolean
guard and its child check. A branching node follows from its local guard and
the two child checks at the exact states specified by the checker.

`generate_checks.py` accepts a finite postorder certificate whose nodes each
carry a concrete state. Every node receives a small certificate definition and
a theorem asserting the original `Row6.check` returns `true`. Terminal nodes
use `decide +kernel`; internal nodes use the two composition lemmas. The parent
proof references child theorem constants. It does not run `decide` on the
descendant tree. Child states in the generated theorem statements are concrete
natural-number literals, and Lean checks the conversions from the original
state-transition expressions to those literals.

Python independently checks the transitions and structural reachability to
catch malformed input early. These Python checks are outside the logical trust
boundary. Every guard and state conversion must still pass Lean's kernel, and
the final axiom audit must report no axioms for every generated theorem.

The generic lemmas and generated example concern the Boolean checker only.
The original checker's mathematical soundness and the bridge from the exact
catalog theorem are separate work. No bound on the mathematical search size,
completion of the exponent-7 certificate, or solution of the root problem is
asserted here.

## Included files

| File | Purpose |
| --- | --- |
| `Row6ProofComposition.lean` | The two generic advance and branch lemmas. |
| `generate_checks.py` | Bounded postorder JSON to Lean proof-module generator. |
| `check_generated.py` | Resource-capped compiler driver and source-bound receipt writer. |
| `examples/row6_c5e2_twelve_nodes.json` | Concrete twelve-node input, parameters, states, and primary-source provenance. |
| `example_generated/` | Three four-node proof modules, a root wrapper, and generation hashes. |
| `example.receipt.json` | Passing compilation receipt and complete theorem axiom audit. |

## Verified result

All five new modules compile with exit status zero and empty stderr under Lean
4.33.1. Every one of the fifteen declarations requested by the audit reports
that it depends on no axioms: two generic composition lemmas, twelve node
checks, and the final wrapper. There are no `sorry`, `admit`, custom axioms,
`native_decide`, or unsafe declarations in these Lean sources.

| Module | Wall time, seconds | Peak resident memory, KiB |
| --- | ---: | ---: |
| Generic composition | 2.348962 | 497,260 |
| Nodes 0 through 3 | 1.350393 | 505,256 |
| Nodes 4 through 7 | 0.920030 | 505,688 |
| Nodes 8 through 11 | 1.104381 | 506,468 |
| Final wrapper and printed proof | 0.794262 | 489,828 |

The measured total is 6.518028 seconds; the peak is approximately 495 MiB.
The receipt includes the printed proof of node 11. It applies
`branch_of_children` to the opaque constants `node_000008_ok` and
`node_000010_ok`. Node 8 in turn references node 7 from the preceding module,
so the example also exercises a check across a compiled-module boundary.
The earlier w36 pilot additionally put the complete branching parent in a
separate module from both children.

## Reproduction

Use Lean 4.33.1. The existing workspace environment is
`/workspace/scratch/0cb2449a39b6/lean-env/environment.sh`. The example imports
only the original `ThmAChecker` and `Row6Checker`, not Mathlib. Their exact
previously verified source hashes are enforced by `check_generated.py`:

| Source | SHA-256 |
| --- | --- |
| `ThmAChecker.lean` | `ff97f7ea9a92ba51d85366f3857c9c5fd44d801cf22484566e0065ebeeceda43` |
| `Row6Checker.lean` | `18b9fd815ab14bc43d6aab142a61623b76cc96b6945269055ab470dfa23ba855` |

To reproduce in the current workspace:

```bash
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh
cd /workspace/scratch/0cb2449a39b6/math-work/research/math-fleet/workers/w43/runs/20261204T2012Z-erdos1052-e7/proof_composition
python generate_checks.py examples/row6_c5e2_twelve_nodes.json example_generated --batch-size 4 --max-nodes 64
python check_generated.py example_generated --dependencies /workspace/scratch/0cb2449a39b6/audit/row6-composition-pilot --build /workspace/scratch/0cb2449a39b6/audit/row6-w43-driver-build --receipt example.receipt.json
```

The dependency directory must contain the two exact primary `.lean` files,
their compiled `.olean` files, and the prior passing `pilot.receipt.json`.
For a clean reconstruction, worker w36's `row6_composition_pilot` directory
contains these source files and `check_pilot.py`, which regenerates the
dependency objects and its complete receipt with the same resource limits.
Use that reconstructed directory as `--dependencies`. Generated objects and
transient compiler logs are written to `--build`; the receipt records complete
stdout, stderr, commands, source hashes, object hashes, and peak memory.

Every Lean subprocess has one thread, a 2,048 MiB Lean memory limit, warnings
treated as errors, and an independent fifty-second wall-time limit. The driver
stops at the first failing module. It checks the exact expected set of axiom
reports, rather than accepting an absent or partial audit.

## Input contract and limits

The schema identifier is `row6-state-tree-v1`. Parameters are `z`, `e`, and
`N`. A state consists of a list of roots, capacity, numerator, denominator,
and lower bound. Nodes have consecutive postorder IDs beginning at zero.
Children must precede parents; the last node is the declared root; every node
must be reachable from it. A shared child is allowed only when its one concrete
state matches every parent transition. The input example documents the exact
constructor argument fields.

Naturals can be nonnegative JSON integers or decimal strings. Boolean values,
negative values, and floating-point inputs are rejected. Natural subtraction
and modulo at zero follow Lean's definitions in the independent transition
check. Python deliberately does not decide the local arithmetic guards.

The default limit is 64 nodes. The command-line cap permits at most 4,096 nodes
and at most 64 nodes per module; these are input limits, not measured resource
guarantees. Only the twelve-node example has been selected for this milestone.
The proof modules import their predecessor so that earlier child definitions
and theorems are available. Imported declarations still occupy memory, so
performance on a much larger certificate requires measurement. The small
example alone does not establish that the complete 265,010-node published
certificate or a future exponent-7 search fits these limits.

## Attribution and target separation

The source fixture is nested inside `c5e2_s858` along the path `right`,
`advance`, `advance`. Its parameters are `z = 5`, `e = 2`,
`N = 8,796,093,022,208`; its incoming state is
`([], 2, 26, 25, 7)`. Its JSON provenance records the original source hashes
and the earlier w36 verification receipt hash. The original mathematical
checker and certificate are attributed to the primary v6 source above; this
directory changes their proof packaging and adds generic composition lemmas.

For the separate claimed exponent-7 task, the unchanged checker's direct
parameters would be `z = 3`, `e = 7`, `N = 2^261`, with initial state
`([], 7, 2188, 2187, 3)`. This directory contains no certificate at that state.
Using `2^262` would produce a different gap and would not itself contradict
the target assumption `a >= 262`; the bridge and certificate must use the
correct strict boundary.
