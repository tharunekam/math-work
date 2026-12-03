# MO341854 same-PR repair audit

Existing PR: https://github.com/lefttosolve2/open-math-agents/pull/177886

The original submission `e1a6d5dcfebf0ca3236caa9649b06868de695b85` changes exactly one file from parent `5a687ee8957964c75e9cfa15f7cb806b75f10a30`: `proofs/mo-341854.lean`. Its actual Git tree contains the exact checked packet, Git blob `27be221169753ea9af86f3c5033851d19e3ec38a`, SHA-256 `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c` (41,359 bytes). There is no research-file contamination in the original commit.

Current canonical main observed in the isolated audit clone is `6e07f57fbfe2379da50759c5fb09b7f07f95d020`. The proof is absent, and the registered statement is unchanged. All eleven recorded checker, catalogue, and prerequisite input blobs match the active checker checkout `d61454e96eda304c0866bf78fa53f2c8ba011321` exactly. See `mo341854-current-main-equivalence.json` for every blob and all evidence.

The clean repair is a new child of current main with exactly one added path: the same proof bytes. Preserve PR177886 and update its existing branch with the expected old head `e1a6d5dcfebf0ca3236caa9649b06868de695b85`. Do not create another PR. The parent publisher owns commit construction, coordinated publication, and upstream acceptance observation. This audit created no candidate commit or remote mutation.

The standard check-proof workflow is intentionally skipped for `[batch]` titles. The individual PR metadata error prevents the separate batch runner from reaching its proof checker. The old-parent to new-main trees differ by15,631 paths, but the original proof patch has exactly one. The shallow audit cannot prove GitHub's internal merge-base behavior.

Search found no other open full-target proof filing. The earlier PR158419 is closed and concerns size11 only. The pending index returnedHTTP403, so it supplies no current precedence evidence.
