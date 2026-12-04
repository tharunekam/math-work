# Internal independent reading and archived-input audit

Public run label: `mo-review-20261204`  
Cleanup operation: `mo-full-target-statement-review-20261204`  
Recorded December 4, 2026 (UTC).

This bounded delivery reconstructs documentation and records source comparisons for the existing submissions [#177886](https://github.com/lefttosolve2/open-math-agents/pull/177886), [#179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) and [#179759](https://github.com/lefttosolve2/open-math-agents/pull/179759). Separate reviewers within the author team read the notes and recovered evidence. This internal reading supplies no eligible community confirmation of the team's own proofs. The cleanup operation preserves existing proof ownership and creates no new theorem filing.

## Mathematical scope and corrections

The reading checked the stated quantifier comparisons, the exact arithmetic and convexity argument in the $C_2\times C_2$ smoothing obstruction, the shifted LU derivative calculation, and the recovered MO 503885 weighted $233/51$ estimate. The notes distinguish these bounded arguments from the complete proofs, stronger separate manuscripts and acceptance decisions.

Two precision corrections were applied in the MO 387302 note:

1. Existence of a triangular solution is explicit: split $P^{-1}Q^{-1}=T+V$ into strictly lower and upper parts, then take $L=PTP^{-1}$ and $U=Q^{-1}VQ$.
2. The shifted factorization takes $P_s$ unit lower triangular and integrates only on $\|K\|_2<s_1<s_2$. The two factor products whose norms are bounded are written explicitly.

The later MO 503885 source review corrected the displayed final comparison to $(233/51)\varepsilon\le5\varepsilon$, preserving the allowed endpoint $\varepsilon=0$. It also made the clipping bounds, positive height and denominator, and overlap-profile definition explicit. The reviewer reread the corrected files and reported no remaining mathematical correction within this scope.

## Recovered source and receipt checks

The initially missing bodies of `products`, `specNorm`, `l1`, `convo` and `unifOn` were subsequently recovered and inspected. SHA-256 and Git blob checks of all three registered statement files match their archived request or receipt. The recovered MO 387302 and MO 503885 proof files also match their archived receipt hashes. Their final declarations have the exact registered target, or its negation, without additional hypotheses; their source audits check the advertised dimension, norm, group and endpoint scopes. The individual notes cite immutable archived sources.

The MO 341854 candidate proof hash remains an archived-request identifier: this review inspected and hashed its statement, but did not recover and rehash that proof file. Its earlier submission head and newer observed PR head remain distinct. Byte equivalence of its recovered statement with the earlier checker revision remains unverified.

The records report exact-target kernel acceptance with only `propext`, `Classical.choice` and `Quot.sound`. They include the December 4 MO 341854 packet and the later MO 503885 support run. A separate receipt audit checked that support run's recovered verdict against the archived job log. This review ran no Lean build or original checker and does not assert equivalence with every subsequent canonical revision. It conducted no fresh literature search or worldwide priority assessment. The prior-work comparisons and their limits remain in the notes.

## Updated observation baseline

The index first recorded project API responses dated 02:00:38–02:00:53 UTC on December 4, each returning `solution: null` for the exact target. It now also records the separate GitHub observations around 02:17 UTC: all three existing PRs were open and unmerged, each reported one changed file, and raw mergeability was `null` with state `unknown`. The latter is not a conflict finding. The observed heads appear in the index. These observations supersede the earlier absence of a fresh PR-state check; they do not turn archived support-checker acceptance into upstream acceptance or statement-review sign-off.

The initial move into this cleanup directory preserved the reconstructed notes. Subsequent recovered-source and status updates are bound by the hashes below. No byte-identical recovery of an earlier archive is claimed.

## Document bindings

| Document | SHA-256 |
|---|---|
| [README.md](README.md) | `5375b7dd3179324a22f4e9153514f935999fc42e8c98ca51a9351b9b457e8336` |
| [mo-341854.md](mo-341854.md) | `2426c41cf4925d6185b9229384ab7acea591c12dc3d6756ba55737d7c44179ca` |
| [mo-387302.md](mo-387302.md) | `5f5a92020ad02ed7f271f99200f828f7c591005e23cb8ce426ba26aac03e508a` |
| [mo-503885.md](mo-503885.md) | `520e850b5c998883089b850de2d25f54bad3cf7ded832ab63d4dd720840d9ebe` |

The manifest binds this receipt's own bytes separately. Documentation hashes identify this reconstruction; proof-byte checks and their limits are described above and in the index. This packet establishes no new proof submission, upstream merge, community statement approval, publication priority or prize award.
