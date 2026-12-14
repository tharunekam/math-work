# Exact original packet row 696

Session: `sess-20261214-0603-a4gm`.

Status: IN_PROGRESS. Exclusive claim `h3_row696_ordinary18593_packed_a4gm`
was pushed and immediately read back at
`d1df1c88b5df39b1ef771448a775e10c177f76c4`.

## Required conclusion

The immutable original source is
`61fa3e91347285df3e135ed9ecc204f34b9a0f56:lemmas/E1052H3Ced9/remaining/CellOrdinary18593.lean`,
Git blob `12884183dd7b8b311142077923f572d56d5473c8`, SHA-256
`40b63a7470fd85bb7ff0d77aff11ff8e28c92a5ad5ff60d747f31dd81e5253cf`.
It binds packet 696 to ordinary table index 594, base 18593 and the exact
original hexadecimal cell. The three required statements are the original
row/cell position equality, `WitegNumericInstructions.test .ordinary 18593 cell = true`,
and `(searchMode 18593 53 .ordinary).unresolved = 0` via the original `single`.

The packet and remaining versions of `PureNumericDefault.lean` are the same
Git blob `900aa63f3c5c4f730f6bd0cf57e7bcab624fd965` and match the checked runtime
SHA-256 `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.
The configuration, action, prices, root, 55-child-depth budget, certificate,
table position and target conclusion remain unchanged.

## Evidence and failed routes

`preflight/` preserves the exact original source, manifest binding and raw
diagnostics. Run 48910875871/job150425705439 failed this row's original expanded
whole-cell decision with an explicit Lean kernel excessive-memory diagnostic
after 58.209 seconds, at a 5000 MiB Lean bound and 5121884 KiB sampled peak RSS.
It did not time out. Original diagnostics ZIP SHA-256:
`ffd01be4e3bfcb0d94465effd85b9f483c2290f153a422dc6381ac5dd5d0246b`.

`attempt-packed-1/` preserves this session's separate direct packed pilot,
including its failed source. It terminated by signal 9 after 32.954 seconds
with 1308352 KiB sampled peak process-group RSS and both streams empty. Neither
the 3500 MiB RSS watchdog nor the 300-second deadline fired. The cause is an
external kill; it is not reported as a Lean diagnostic or an accepted proof.
The unchanged whole-cell experiment will not be repeated at a higher limit.

## Current route

The generic exact packed bridge is completed at
`b2f96a5d65ed6dc12efca99c8ab35ae113f65d97` and its scope is released.
The separately verified `Row696/Composition.lean`, published at
`b1e690196fa6e5117ad624a763d90c8e75c23f99`, proves fuel addition as exact Option
bind, joins complete endpoint equalities, and recovers a packed endpoint from
the full-field segment check. Its strict compile, four named standard-axiom
audits and independent native replay all exited 0; complete streams are in
`composition/`.

The untrusted native generator completed in 49.628 seconds with exit 0 and
349917184 bytes sampled peak RSS. It emitted 34 full cursors and 33 segments;
the complete literal source is 57555 bytes, SHA-256
`e0d47fc22fb79e4528d4f545c9d4a445326535f752379a1a82d338e01d87445e`.
The original 805 encoded instructions leave seven pending states at word zero.
Those seven original digit-zero steps are retained, for 812 total fuel and the
exact final cursor `([], 0)`. The segment fuels are 25 times 32, then 5, then
seven times 1. `generation/attempt3/` retains the source, outputs, executable
and source hashes, process observations and successful receipt; both earlier
interrupted generator attempts remain separately recorded. The root's
metadata consistency review confirms the exact original literal and final
cursor but does not count these witnesses as proofs.

Each adjacent segment must be checked independently in Lean. Every ordered
pending child, remaining depth, optional state, state lower bound, tag list,
fraction numerator/denominator and packed instruction suffix is retained.
The generator contributes witnesses only. The composition theorem joins
proved segment equalities without asking the kernel to rerun their union.
Initial and final endpoints must be the unchanged root and `([], 0)`.

`Binding.lean` independently states and proves the original table position.
Its two strict compiler checks exited 0 (4.875 seconds /421932 KiB and
17.322 seconds /370740 KiB sampled RSS). Each subsequent full fresh kernel
traversal reached the unchanged 300-second deadline and was terminated with
exit -15, with empty output; their causes remain unclassified. Both final
receipts and the precise old/new runner versions are preserved under
`attempt-packed-1/binding-1/` and `binding-native-2/`. The later runner uses
absolute release executable paths for reproducibility; the evidence does not
establish that executable resolution caused the prior waits. A target-only
Binding replay and the bounded segment checks are the next gates. Common
imported definitions were already compiled and independently replayed in the
completed exact-bridge packet. No failed fresh traversal is described as a
successful one.

One finite row remains unproved. No whole H3, stock-check acceptance, upstream
filing, performance improvement or root solution is asserted. Preserve the
original Witeg/d425/324f/ced9/f2f3 credits and all active peer scopes.
