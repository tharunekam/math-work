# Direct sign-word exclusions for the fifteen-point Erdős 107 reachability step

Theorem `OMA.E107ReachBridge.verified_words_excluded` proves that 101 of the 990 registered sign words cannot occur in an orientation table satisfying the archived proof's `Laws`. Its 31 reusable implications use 824 applications of the local geometric laws. The exact Lean 4.33.1 compiler and separate leanchecker accepted the 219,708-byte source with source SHA256 `f46db2fbc1d6f650ed245f1ae4e61b06436d7c3769e0b6af18a4f2b98005e311`. The axiom audit reports only `propext`. The 889 other words remain outside this theorem.

The registered reduction is by @animeinc. The finite CNF, formation of the 990 sign words, and archived compact H2 candidate are from W9061580. This follow-on uses verbatim copies of its finite orientation-table types, chain predicates, and six `Laws` fields. The worker's unchanged archived candidate and its corrected two-occurrence binder rename are preserved separately. The source checked here is a local mathematical lemma for the open registered H2. The full H2 proof has its own stock check. The cash prize concerns the original Erdős problem. [Registered parent](https://github.com/lefttosolve2/open-math-agents/pull/181847) · [Archived candidate](https://github.com/tharunekam/math-work/tree/ae75cd4ce4a17da84d06ceea6d6da83c1df4e56a/research/math-fleet/workers/w9061580/erdos-107-reachability-h2/compact) · [Full candidate and check](https://github.com/tharunekam/math-work/actions/runs/48056256732)

## Mathematical verification

Each case starts with fourteen consecutive triple signs and two additional central triple signs. The finite enumeration tests local clauses forbidding a positive chain of five points, a negative chain of six, an alternating triple of signs inside a four-point packet, and the two prohibited endpoint coincidences. If all except one literal in a clause have been falsified, the remaining literal is forced. The trace records each forced sign and its original geometric law. Backwards traversal from the first contradiction drops unused implications. The Lean generator translates each remaining implication directly into an application of the associated `Laws` field. A pattern may give the same contradiction for several different initial words.

The 46 cases that already close from the two chain laws admit an eight-point argument. On increasing points with consecutive triple signs `++?---`, the middle triple makes either a positive five-point chain or a negative six-point chain. The argument also applies to `---?++`. The separately verified `E107HingeCase.lean` proves both forms and applies the first to the index-266 word 4458 on points 5, 6, 7, 9, 10, 11, 12, 13.

| Local laws included | Words excluded out of 990 |
| --- | ---: |
| Two chain laws | 46 |
| Chain and packet laws | 46 |
| Also the endpoint separation involving a triple and a five-point chain | 72 |
| All six fields, with the central signs as units | 101 |

In a separate computational pass, assume one further triple has one of its signs and propagate. If it yields a contradiction, assign the opposite sign and restart propagation. Iterating this operation in the documented order finds contradictions in 303 further words, leaving 586. The CSV records all 990 outcomes across 1,576,640 probes. These 303 exclusions have an arithmetic computation receipt only.

## Replay

Use the corrected candidate blob `12c3c4d459c3d23cf4f32ae2b24c62d064bed7f1` as `$candidate`. Its SHA256 is `6db022f48550741c16b145526c2b0fbfd37cc6edebc65a6498e50d41c7457f84`. The two C++ programs compile with a C++20 compiler. The Lean command uses the official x86_64 Lean 4.33.1 installation at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

```sh
g++ -O2 -std=c++20 -Wall -Wextra -Werror semantic_closure.cpp -o semantic-closure
./semantic-closure semantic-trace.txt > semantic-cases.csv
python emit_semantic.py --source "$candidate" --trace semantic-trace.txt --out generated
cd generated
lean -j1 -DElab.async=false -DwarningAsError=true -o E107SemanticTranche.olean E107SemanticTranche.lean
LEAN_PATH=. leanchecker E107SemanticTranche
cd ..
g++ -O3 -std=c++20 -Wall -Wextra -Werror semantic_lookahead.cpp -o semantic-lookahead
./semantic-lookahead 0 990 > semantic-lookahead.csv
```

`generate_exact_shards.py` constructs independent verification modules for the original full candidate. It retains all declarations before the original 990-case guard and exposes that predicate as `AuditedCase`. For each index a generated theorem checks the identical `caseResult` by kernel reduction. The final module imports all shard theorems and applies the original `target_from_checks`. Generating the modules creates no verification verdict for their guards. The interval assembly lemmas themselves have passed the native compiler and separate kernel replay. Invoke `python generate_exact_shards.py "$candidate" empty-directory --width 5` to generate 198 shards, their base, the assembly module, and the source-hash manifest.
