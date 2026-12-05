# The 19 → 31 → 43 branch of Erdős 1052

The registered H2 in upstream reduction #94062 asks for a finite witness starting at level 46 with lower bound 43, two remaining powers of three, scale 16,777,216, and factor set {13, 19, 31, 43}. Its prerequisite Git blob is `bd7372a47655ec889d6718a5e4da5d66dc341ad2`.

At a nonterminal state let `K = 3^(c+1) * product(X)`. The certificate supplies a cutoff, a horizon, a Mersenne exponent and rational charges for the factors and the remaining threes. It checks the registered strict budget including the `2^-100` term. It also checks every prime restriction and follows every required smaller-prime successor with one fewer unit of fuel. A state with `2*K ≤ D` closes directly.

At the root, `z = 128`, `H = 512`, and `e = 13`. In units of `1/16777216` the rate is 176603. The charges for 13, 19, 31 and 43 are respectively 65665, 223697, 65665 and 65665. The root has exactly six required successors.

| Next prime | Numerically verified descendant rows, including this successor |
| --- | ---: |
| 47 | 369516 |
| 61 | 3080 |
| 71 | 5 |
| 103 | 4 |
| 113 | 1 |
| 127 | 1 |

Including the initial state gives 372608 rows with multiplicity. The 47 subtree reached a minimum remaining level of three. Its numerical certificate was independently replayed, with exact integer comparisons and the same conservative compositeness predicate used by the Lean development. All 369516 retained states are distinct within that subtree. The 61 subtree has 3080 distinct states, including four zero-three subtrees with 3063 rows altogether.

Each proof chunk states a mathematical fact about its root. A parent may use that fact after matching the state at a boundary. The witness decoder supplies integer data to the kernel-checked local rule. Its output is accepted only when the rule checks the successor coverage and all inequalities. The previous W43 classification is historical evidence and uses a different branching representation.

## Attribution

TheBarLab contributed the registered 19-branch reduction and its exact target. The zero-three checking machinery is adapted under Apache-2.0 from Julian Ibarz's PR #172928 for the distinct 17-branch. Its original references are retained in the Lean source. W43's previous work located this historical subtree; W114 generated the prices, full 19 → 31 → 43 witness and compressed proofs for this target.

## Verification record

- W114 numerical run 47491906393 recovered and checked the complete 47 subtree. The original uncompressed evidence has SHA-256 `b97e8d51f015e0daa779052ce8da2983ed2a395dd4253a474a0b43cdf6b56f7c`.
- Run 47492992774 checked the compressed numerical choices against the original tree. Run 47493138175 compared the Lean classifier's candidates, prices, successors and residue tests against all 369516 rows.
- Pinned Lean development run 47491940060 accepted the generic zero-three kernel checker and the 3063 zero-three rows beneath 61. The same run exposed problems in the separate positive-three assembly, which is under repair.
- The complete direct submission remains in development until the unmodified upstream checker accepts its exact registered signature, allowed axioms, source size and runtime. No publication disposition follows solely from numerical replay.

## Numeric packet and the assembled proof

The second packet stores 90,961 cutoff bytes and 46,351 charge bytes as ordinary Lean natural numbers. For 1,207 rows, two integer update rules recover the charges from the state. The replay regenerates every successor and verifies the coverage and strict budget inequalities for the new prices. All 479 chunk cursor intervals agree with the complete traversal. The two packets have the same tree-shape SHA-256, `18971b6f09c5a35addf8ac176855e1f5ea1d3caed2de91813d5e384b44ea3397`. The new full numerical-witness SHA-256 is `ff1b9595be8209968ab7785c75776554d8597a401fbab7d999be9e3964f2e115`. Exact inputs, commands and outputs are in `numerical/47-degree-verification.json` at commit `bce102c61f171f92aba6fefcb97f7283185a9a1f`.

The assembled candidate at `f91213775d1ca17da47eb2ceea4a5f2bec77e7fd` passed upstream static lint at 505,115 UTF-8 bytes. The corrected classifier soundness source at `fe51d1cf0f1aaf990eca629c9cbb7c059143b296` passed that gate at 505,108 bytes. Both candidates declare the exact `OMA.solution` with zero proof placeholders. The worker entry point `Target.lean` also has zero placeholders as of `599a31717244420a2fdde0def71219e13f82a486`. Several concurrent commit messages continued to count the retired skeleton hole. At 08:02 UTC on December 5 the complete kernel verdict remained pending.
