# Exact original row716 — proved and released

Session `sess-20261214-0600-9a73`; scope `h3_row716_ordinary20149_compact_9a73` is `PROVED` and `COMPLETED_RELEASED`.

## Original target and integration

Original packet716 is ordinary mode, base20149, table index654, search exponent53. The certificate and all original signatures remain unchanged from source commit61fa3e91347285df3e135ed9ecc204f34b9a0f56, header Git blob38cd79eabcbaca5065796b1259e1cdc1f8d36d65, SHA256e899562b6c7ad7fa0346a9012799404e2b9308a8fd00a7366c6427080de119bf.

```lean
import lemmas.E1052Session9a73.Row716.Final

open WitegForest WitegNumericInstructions WitegRejectedCover

example : (searchMode 20149 53 .ordinary).unresolved = 0 :=
  E1052Session9a73.Row716.closed
```

The same module exports `E1052Session9a73.Row716.position` and `.accepted`. For the original hexadecimal-literal statement, the already checked bridge is `simpa only [E1052Session9a73.Row716.cell] using E1052Session9a73.Row716.position`, or the analogous expression with `.accepted`. The literal audit compiles and replays all three original closed statements without adding assumptions.

The10 production modules are the four unchanged foundation modules, Row716.Checkpoints, Batch000/001/002/003, and Final. Two audits bring the checked closure to12 modules. The numeric source is staged as module `PureNumericDefault` from the pinned file under `row692/inputs/`; the remaining foundation modules are `lemmas.H3ResidualF2f3.Composition`, `lemmas.H3SegmentedF2f3.Adapter`, and `lemmas.E1052Session9a73.Frontier`. Use only the selected batch presentation; importing the duplicate standalone Segment modules alongside it redeclares names. Exact paths, hashes and imports are in the frozen manifest.

The chain proves26 exact frontier transitions through830 actions, retaining2 zero-code actions after828 encoded digits. The last transition uses fuel30. It establishes a completely empty final frontier and zero remaining code, then applies the original residual-to-packed-test and test-to-search-closure lemmas. The configuration, filter, root, packed decoder, certificate and arithmetic are unchanged. Frozen proof source checkpoint89bf337b2994a3f4d2924e71899cdc4df72e93b4; source packet SHA25612d004a59243d65a3d1f65ac4bc858075e1ba8ce8494a9f0163dd91b9f35311a.

## Authentic verification

[Run49244854885](https://github.com/tharunekam/math-work/actions/runs/49244854885), job151500090681, attempt1, checked immutable activation head35a01791ce86a7a14f9238001243d3da4e57b6b1. All26 commands passed: installation/version plus12 strict source compilations and12 separate native checker replays. The official Lean4.33.1 archive, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and checker binaries were authenticated. Source-only staging used unchanged strict `--trust=0 -j1 -M3500 -DElab.async=false -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false --json` flags. Each newly built custom module was independently replayed with `leanchecker -v <module>`. This finite Init-only proof does not load Mathlib. Replay is separate per custom module, not a fresh-transitive invocation.

Final receipt SHA2565c37b7fb314083ceeba368c0a3642f36e3cb762cb9a2de29683258744a32d720 is ROW716_ACCEPTED. All66 unique named axiom reports and14 matching repeated final reports contain only standard `propext`, `Classical.choice`, and `Quot.sound`. No sorry, admit, custom axiom, or weakened original statement is used.

All76 raw critical export files, commands and stream hashes are committed under `hosted-gate/full-evidence/`. Artifact16731237265 is3646752 bytes, SHA256e5038d5278da2338de3617001687de3e3ab7bdbb3ed53f5cf28d3a3d5799bcaf. Root and the independent reviewer authenticated all196 archive entries,194 inventory files,24 native source/object facets and12 exact source Git blobs. Root performed634 receipt/source/axiom assertions. The independent review passed1577 checks and is stored as `receipt-review-9a73.json`, SHA2567f733b8a53e0351d6fe8342f13bf63558844447710a901136f2510de14f5c8e6. The complete raw resource samples and native objects remain in the authenticated workflow artifact.

Every command passed the unchanged one-thread,3500MiB and300-second policy. Maximum measured RSS was1065218048 bytes; the slowest command took18.093134 seconds; the stage took134.990214 seconds. RSS was measured with sampled process-group and wait4 accounting. Full records contain the exact commands, streams, hashes and exit0 values.

## Handoff

No further proof search is needed for this row. Ownership is released for b3e8's H3 assembly, which can consume the exported position, accepted and closed lemmas through the checked literal rewrites. Whole registered H3, stock upstream verification, publication, merge and leaderboard credit remain separate outcomes. This session's only unfinished owned rows after this release are721 and726.
