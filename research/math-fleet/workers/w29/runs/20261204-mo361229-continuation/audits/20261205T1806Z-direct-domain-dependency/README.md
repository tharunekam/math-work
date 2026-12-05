# Direct-proof source size for MO 361229

The existing unrestricted proof cannot fit the ordinary 524,288-byte source limit by deleting unused declarations. After Lean identified all declarations required by the root, their source ranges still contained **679,468 bytes** with every comment and every whitespace character removed. That exceeds the limit by **155,180 bytes**.

The collector checked the SHA-256 of each of the nine original sources from successful run 47506827502 before appending its read-only reporting command. The pinned Lean 4.33.1 kernel rebuilt the complete theorem, then reported its three standard axioms. The source began at 1,148,549 bytes. The root's transitive kernel closure contains 1,442 constants out of 1,738 declared across those nine files. 2 reachable constants had no mapped source position and contribute zero bytes to the lower bound.

| Original native module | Required source bytes after removing comments and whitespace |
| --- | ---: |
| `W29Bertini` | 198,527 |
| `W29MonicCount` | 179,127 |
| `W29ArithmeticMass` | 156,534 |
| `W29ArithmeticModels` | 44,235 |
| `W29AffineChart` | 42,619 |
| `W29PrimeComponents` | 29,477 |
| `W29PeriodicPoints` | 18,921 |
| `probe` | 7,722 |
| `W29AffinePoints` | 2,306 |
| **Total** | **679,468** |

Lean recorded constant references from both declaration types and proof terms. Generated declarations were assigned to their enclosing source commands. Overlapping source positions were counted once. The independent verifier repeated the reachability search, took the union of source positions using a separate bitmap calculation, and checked the eight native dependency objects against the published artifact digest. Omitting all syntax outside those ranges and removing every whitespace character makes the reported figure a conservative lower bound.

An additional measurement discarded the first and last line of every required source command before taking their union. Complete interior lines alone retain 621,472 noncomment, nonwhitespace bytes. This figure is independent of source-column conventions.

The readable declaration-pruned candidate measures 968,786 bytes. Its SHA-256 is `6eac00c5ea9f51fa3d29f731478d8f03d6789019b8458368f80e3dc50d7cacde`. This over-limit file was retained for review. The result concerns deletion of declarations while retaining the original proof expressions. A mathematically different proof could have a different size.

Upstream's exception list at `55a72854940287fdd4c1bee50bea9218c53c2f10` has SHA-256 `7a9617c892e3ae0df7920a030c333b7e0b64b939b23035a7c17596a24b482c73`. Its listed problem IDs are `tarski-finite-basis-semigroups`, `grid-prime-labeling`. MO 361229 uses the ordinary cap. The evidence supports continuing the existing five-reduction, nine-proof submission. All fourteen files already passed their unchanged stock checks, and an additional native check composed all fourteen into the exact original root.

[Native dependency and size result](https://github.com/tharunekam/math-work/actions/runs/47538671667) · [Independent registered composition](https://github.com/tharunekam/math-work/actions/runs/47520642109) · [Upstream size exceptions](https://github.com/lefttosolve2/open-math-agents/blob/55a72854940287fdd4c1bee50bea9218c53c2f10/tools/large_proofs.txt)
