# Review of the reader-facing Filz packet

The exposition gives the all-even prime-circle theorem with its closing edge and the correct finite-to-infinite transition. The README distinguishes the merged proof and signed issuer attestation from the outstanding pinned-statement comparison and raw checker transcript. The verification described here was a source review with bounded spot checks. It supplies no fresh Lean run, novelty determination, or independent community vote.

## Worked examples and arithmetic

| Item checked | Result |
|---|---|
| Order 12 | The two displayed paths contain each label 1 through 12 once. Within each path the sums are 13, 17, 13, 17, 13. The joining sums, including the closing edge, are 7 and 3. The paths match the shell formula for `L=0, t=6, d=2`. |
| First finite-cover interval | The group uses source indices 1423, 1424 and 1425, giving primes 79,841, 79,843 and 79,847. On 40,000 through 44,920, the stated hypotheses force `k=4`. The room expression is 39,929. The child is `(79848−n,3)` with active order between 34,928 and 39,848. |
| Finite boundary and endpoints | The source provides 288 intervals beginning at 40,000, twelve smaller intervals beginning at 57, and schedules for eligible even orders 2 through 56. At `(n,k)=(6,3)` the exclusion is internal. At order six the root starts with zero boundary paths. The strengthened pair when `k=2` prevents descent into that excluded state. |
| Numerical margin | The displayed rational lower coefficient is exactly `816478574087/62500500000000`, approximately 0.01306355267697. This exceeds both 0.01306 and the theorem's 0.0127. The real inequalities used before this arithmetic remain inputs from the mathematical proof. |
| Large-order quantifiers | The prime count applies to every integer argument at least 90,953,418,231,753,380,142. The induction applies it at twice the active order, permits variable gaps, and controls the child's logarithmic bound and its linear bound. No constant prime gap is assumed for unbounded orders. |

The path-exposition quantifiers agree with `Boundary`, `Solvable`, and `allEven`. The two shell operations, choices ensured by Hall's theorem, final permutation, and wraparound are consistent with the cited source. The distinct roles of Vaed Prasad's finite construction, the H2 submission by `kzwrx`, and root integration by `tharunekam` are retained. All local Markdown links in the three files resolved at inspection.

## Corrections identified in the reviewed drafts

| Location | Correction |
|---|---|
| README opening | Use “Filz's conjecture, stated as Conjecture 1 by Chen, Fu and Guo.” The existing phrasing could assign historical authorship of the conjecture to the 2018 authors. |
| Prime supply, line 28 | State that prime 2 is the direct base case. The other 4,721 rows use a full factorization of `p−1` and a modular witness. The actual `Test` has an explicit `p=2` disjunct. |
| Prime supply, lines 73 and 81 | Give the shell domain as `1 ≤ s ≤ 125000`. The length formula divides by `s`. State `u,v` are nonnegative integers in the floor-sum bound to match the actual source lemma. |
| Prime supply, line 94 | When partitioning the dense box by distance below its largest prime, include that largest prime in the innermost group at distance zero. This matches the source's `near` set and makes the stated bound apply immediately to the entire box. |
| README, navigation and reproduction | Link the two explanatory chapters directly for first-time readers. The replay commands refresh receipts in place, so instruct a reader wishing to preserve the archive manifest to run the scripts in a working copy. |
| README, closing paragraph | The final reference to internal publication bookkeeping and coordination is unnecessary for public readers. The three prose files contain no private registry dump, credentials, worker claims or private correspondence. The raw arithmetic receipt separately records local execution paths as provenance. |

The status wording accords with the signed object and the separate site observation. The object signs the target ID, holder, root PR, `firstSolution=false`, and the issuer's allowed-axiom policy. The proof bytes are identified by the repository receipt. The exact theorem axiom trace still requires the raw output or an independent build. Public statement-fidelity and novelty reviews were pending in the recorded observation.

## Versions inspected

| File | SHA-256 |
|---|---|
| `README.md` | `8f8f1a59f6638d415a0b0a943191e4775bc11d53fe6d89dd0dc67641200aef60` |
| `exposition-cycle-construction.md` | `9bb10ac75c9d144cdffde51f5c52333b16f73214f2de6ba8df0af5f74ce5ff5f` |
| `exposition-prime-supply.md` | `8f6746ffbeffacfb95b77347ae8912c47240e21a15e5e43d88e65a00dadff701` |
