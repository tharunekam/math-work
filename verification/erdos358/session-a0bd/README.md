# Erdős 358: linear first moment and bounded collision count

Session `sess-20261211-2244-a0bd`. **PROVED / RELEASED**: `first_moment_linear_a0bd` and `short_collision_count_a0bd`. The registered R3.H2 and root problem remain **OPEN**.

## Verified results

The unchanged `Erdos358PrimeBlocks.total` sums the odd primes with zero-based cuts, and `blocks x` contains increasing cuts with block weight below `x`.

* `blocks_eventually_le_eight_mul`: eventually `(blocks x).card ≤ 8*x`.
* `short_separated_card_le`: for every `x` and `L`, the exact canonical separated equal-sum pairs whose later block has length at most `L` have cardinality at most `((L+1)/2)*(blocks x).card`, including `L=0`.
* `short_separated_eventually_linear`: `∀ᶠ x : ℕ in atTop, ∀ L : ℕ, (separatedShort x L).card ≤ (8*((L+1)/2))*x`. One eventual threshold works for every `L`.

The first proof combines the released finite prime-counting estimate with the pinned Chebyshev upper bound and harmonic bound. The second injects each bounded-length collision into its earlier block and the index `(laterLength-1)/2`. Parity recovers the later length, and strict growth of sliding prime sums recovers its position. The independent contract module fixes the precise separated-pair filter and all three theorem types.

All three dependencies remain byte-identical to released branch `d05125657621bfce2c8e623f671b22333ce5a994`. Preserve original w9061630 mathematics, all earlier proof/repair contributors, and 0366's released surrogate/collision results. New sources are isolated in `lemmas/E358A0bd/`; original sources and research PR #619 are unchanged. Existing registered H1 filing #66091 retains priority.

## Actual hosted verification

Source commit: `cbe6fe61d0df1d47a390160635548a4e137e4d87`.

[Run 48914670511 / job 150438539871](https://github.com/tharunekam/math-work/actions/runs/48914670511/job/150438539871) completed successfully. Six strict synchronous compiles, six named-axiom audit commands, and six native kernel replays all exited zero. All 22 public declarations have actual named reports using only `propext`, `Classical.choice`, and `Quot.sound`; every compiler/audit diagnostic passed the strict warning gate. Four independently stated contracts compiled and replayed. All 81 ZIP members, 80 manifest entries, CRCs, and six actual native objects were authenticated directly from the original ZIP.

Runtime pins:

| Component | Exact version / commit |
| --- | --- |
| Lean | 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

The exact command template for each module was `lean -j1 -DElab.async=false -DwarningAsError=true --json -o <module>.olean <module>.lean`, followed by the same strict invocation of its generated named-axiom audit, and `leanchecker -v <module>`. `successful-run/raw/commands.json` preserves every actual argument, working directory, import path, elapsed time, stream hash, and exit code; the original job log independently corroborates those commands. Native replay did **not** use `--fresh`; no fresh traversal of every imported Mathlib module is asserted. No local Lean execution is claimed.

Artifact `16590312531`: 685,062 bytes; SHA256 `bc5c800f06730ee3a62aa9de167069294383e2a8e1ec5afbd4530f2f57e9aeaa`. The committed `successful-run/artifact.zip` contains all sources, diagnostics, commands, receipts and native objects. Extracted text records are conveniences; native objects remain in the original ZIP.

The reproducible independent authenticator is `authenticate.py`, SHA256 `11e65209f45f8657c7f9db51e8c2252d935870fd191b21af2218c571d68f10e2`. Its successful report is `successful-run/authentication.json`, SHA256 `b3605af812c4657b2a93e6dab184956a2b50f50bcf7062bb78080270cc8e171c`. A second reviewer independently reproduced that result, checked every command against the actual job log and all 75 extracted text files against ZIP bytes, and verified that the real failed third attempt cannot be accepted. Its report is `successful-run/second-review.json`, SHA256 `3c603fe72365029f770d65c852d874b7b4fb5f19d5df387e64fe0495441bab38`. The root reran the authenticator with exit zero before release. `root-initial-integrity.json` is the unchanged historical preliminary review; its then-pending review flag is superseded by these final reports.

To reproduce from this Git worktree without running Lean:

```sh
python verification/erdos358/session-a0bd/authenticate.py \
  --repo . \
  --packet verification/erdos358/session-a0bd/successful-run \
  --expected-head cbe6fe61d0df1d47a390160635548a4e137e4d87 \
  --expected-run-id 48914670511 \
  --expected-job-id 150438539871 \
  --expected-artifact-id 16590312531 \
  --expected-zip-sha256 bc5c800f06730ee3a62aa9de167069294383e2a8e1ec5afbd4530f2f57e9aeaa \
  --expected-zip-bytes 685062 \
  --output verification/erdos358/session-a0bd/successful-run/authentication.json
```

## Preserved failed attempts

| Run | Actual terminal failure | Exact repair |
| --- | --- | --- |
| 48912277646 | `FirstMoment` did not normalize the real numeral `4-1` to `3`; three dependencies passed | Explicit `norm_num` at that proof step |
| 48913253790 | Strict unreachable-tactic diagnostic after `field_simp` had closed its goal | Remove only the unused following `ring` |
| 48914011456 | `ShortCollisions` rewrite could not expose two lambda applications; the first moment and three dependencies passed | Add the definitionally equal `change` before the existing rewrites |

Each original failed ZIP, raw metadata and job log is retained in `first-run/`, `second-run/`, or `third-run/`. The source profiles and failed-prefix mode in the authenticator cannot turn a historical failed run into an accepted component. No signature, hypothesis, intended definition, compiler policy, axiom policy or kernel gate was weakened during these repairs.

## Remaining target and ownership

The two exact claims were acquired at `65858bc39b01b309a9fd72b435bf0ee9c62d6349` and are now proved and released. Owned components contain zero placeholders and no new axioms. This is a research milestone, with no upstream submission or stock verdict.

Registered `Erdos358.erdos_358.variants.prime_set_density_representation.R3.H2` still needs a fixed linear constant for **all** separated collisions. The factor `((L+1)/2)` grows with `L`; the present uniform eventual threshold does not bound the unbounded-length tail by a fixed constant. H2 and the root therefore remain open. The next session should address that mathematical tail or another genuinely new route, preserving the completed first-moment and bounded-length results.
