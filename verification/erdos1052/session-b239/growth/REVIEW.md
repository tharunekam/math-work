# Growth packet parser repair and current static preflight

## Exact change

The fourth source is the original 105,742-byte file at fork commit
`e08e635ba94178a1402434c28ad5959b2d7a9070`, Git blob
`45ba87757e513934d072364c67d91ac7c97cd051`, SHA-256
`4721d68da6cdda7f2da17a983c6a9d2f717111e531191469427f7e1370eab8db`.
The independently calculated source hashes match the original frozen manifest.

The complete 2,307-line source was read. The observed stock parser error occurs
at `intro over` in `SevenBudget.support_bound`. This binder is renamed to
`hover`, including its one use in `Nat.mul_dvd_mul core hover`. Exactly two
identifier occurrences change. Every other byte, declaration, theorem type,
certificate, import, and attribution remains unchanged. The other three packet
files are byte-identical to their original sources.

The repaired H1 is 105,744 bytes, Git blob
`d6d6e62aa9e89b35d9f31410660fc4df3a8488d9`, SHA-256
`ee1978da6c53ce4f0cdf617ca26aa85aa7b5f63f316716dbc85dc04d26e88940`.
See `binder-rename.diff`, `original-manifest.json`, and `prepared-manifest.json`.

No further concrete defect was identified during the complete source review.
This review does not replace Lean verification. The prior stock run's two
unsolved-goal messages occurred around the parser failure; the new complete
stock run must establish whether they disappear after the binder repair.

## Static preflight

All four prepared sources passed the unchanged current upstream `tools/lint.py`
with exit 0, recognized exact targets, and no errors at canonical
`02309d0fe15b81e037d127539efcb54b1f1b849b`. The linter blob is
`1de1860775096b64aa201a05483e73a5b8309d61`. The preflight uses the original current
ancestor sources and the two proposed reductions in dependency order. It does
not substitute a projected ancestor. `lint-preflight.json` records all commands,
source bindings, and complete lint responses.

No Lean run has been performed in this scratch environment. Its native Lean
runtime is unavailable. None of these files is represented as freshly stock
accepted.

## Fresh stock harness

The independent workflow lives at `.github/workflows/erdos1052-growth-b239.yml`
and reads `verification/erdos1052/session-b239/growth/check-clean-fork.sh`.
The scratch template and pinning helper are in `harness/`; the owner supplies
the fresh canonical base and four ordered source commits.

The runner preserves the proven Windows 2022 dependency setup. It uses the
unchanged current upstream checker blob
`84414348e06261a37e47ac0973cc387e8e8ec182` and current trusted guard blob
`b706f59bb5a3532a0bbff16dc0ca4003d4095aa2`. The checker itself enforces the guard's
exact output location; the receipt additionally requires the acknowledgment.
It retains original ancestor builds, exact source and commit checks, one Lean
addition per ordered commit, all four exact target checks, warning checks,
named axiom audits, and source-bound artifacts. Only the fourth expected source
hash changes. The original workflow and archived artifacts remain untouched.

## Provenance and mathematical scope

The growth estimate, arithmetic prime-factor exclusion, and assembled four-file
packet are due to `sess-20261209-0315-6070`. The source credits @lettucrisp and
the parent reduction's contributors, bounded-support estimates from
`sess-20261208-2233-2b25`, and @bennybuoy's related fixed-core work in PR #96889.
The final H1 also credits W154's Repeated53Levels and registered level-18
catalogue for its Lucas modular-exponentiation verifier.

Session b239 contributes only the binder repair, current-checker replay,
priority reconciliation, and publication handling. The root Erdős 1052 theorem
and the remaining support-growth hypothesis stay open.
