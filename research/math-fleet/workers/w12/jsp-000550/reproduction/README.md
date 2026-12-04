# Source-only reproduction

`research-sources.tar.gz` contains the exact relative `search2/`, `general/`,
and `a/` source/receipt layout. `ARCHIVE_MANIFEST.json` lists every member and
its SHA-256. It contains no executable binaries, Lean objects, or third-party
paper text. Extract into a new directory, then follow `search2/REPRODUCE.md`.
Some calculations cover more than a hundred million necessary directions;
their smaller independent controls are separately available.

The readable `all-length/` directory exposes the new source and proof files.
Large raw receipts needed by its drivers are included in the archive, not
silently omitted from reproduction. Legacy source versions and receipts remain
under `search/` and `complete-search/` for historical comparison.

## Lean

All checked Lean sources are under `../lean/`. With the runtime from this
session, run from the packet directory:

```sh
python3 c/replay_k5_certificate.py --source-dir lean \
  --runner reproduction/run_lean.py --out /tmp/jsp550-k5-replay.json
```

The runner uses the existing pinned cache and its shared runtime lock. For a
different installation, set its RUNTIME constant to that installation's root;
keep the pins below and do not bypass a shared runtime's lock. The proof
sources themselves require no local-path changes. The replayer builds every
local module from source in a new temporary directory.

- Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The separate all-length modules use this additional order after IntervalDefect:
Transport, GeneralDefect, PeriodicDefect, ExtremalDefect. They have their own
exit-zero receipts and exact local-import hashes. The sixteen-module clean
replay is specifically the bounded length-five proof, not those additional
modules or the whole original conjecture.

## Additional frozen research

Extract `additional-sources.tar.gz` over the earlier source archive. It preserves the exact additional `general/`, `search2/experimental/`, `search2/cover-review/`, `search2/rank-review/`, `c/`, and catalog-audit layout. Its own manifest binds every member. Source and exact outputs are included; runtime binaries are not. PARI/GP 2.17.2 and the standard Python library reproduce the number-field checks. The runtime fingerprint record identifies the read-only executable used here; substitute your own path in the shell commands.

Run `general/norm43_field.gp` before each GP review as indicated in the notes. The standalone Python `search2/cover-review/verify_lifts.py --receipt search2/cover-review/control-roots.json` checks all fourteen field square identities without PARI. The compact independent five-disk command from this source layout is `gp -fq -s 512M general/norm43_field.gp c/four_thirds_five_disks.gp`.

The upstream Simon scripts are not vendored. Fetch their exact immutable URLs from `root/pari-simon/upstream-manifest.json` into that directory and verify their SHA-256 values before reproducing the rank-method probe. Preserve upstream license notices. The supplied source review explains why default probabilistic output must not be treated as a certified rank upper bound.

After building GeneralDefect, additionally compile ProjectionInterval. Its independent replay receipt is under `../review/`. No rank43 output or full rational-point completeness is included in this archive.

## Rank-four completion of the 4/3 coefficient case

Extract `rank-four-sources.tar.gz` over the previous archives. All its entries are also visible under `../rank-four/sources/`. Its manifest is `RANK_FOUR_MANIFEST.json`. This contains the exact global Selmer certificate, four points, complete local classification, independent reviews and root replay receipts. The original problem remains open.

## Ratio-two reduction and auxiliary arithmetic

Extract `ratio-two-sources.tar.gz` over the earlier archives. All entries are visible in `../ratio-two/sources/`; `RATIO_TWO_MANIFEST.json` lists hashes. The global rank bounds and original problem remain open.

## Coefficient-three completion and further descent

Extract `descent-sources.tar.gz` over the earlier four archives. All entries are visible in `../descent/sources/`; `DESCENT_MANIFEST.json` lists hashes. The complete coefficient 3 result is assembled in `../ratio-three/README.md`. The original problem and five other coefficient ratios remain open.

## Corrected covering sieve and local feasibility

Extract `sieve-sources.tar.gz` after the earlier five archives. `SIEVE_MANIFEST.json` binds its entries. The sources are also visible under `../descent/sources/`. The archive contains actual root replays, the finite-field correction audit, the two complete simultaneous coefficient12 witnesses, and the precise remaining global obligations. No new complete coefficient or original solution is claimed.

## All-length restrictions and coefficient-twelve partner tests

Extract `original-and-pairing-sources.tar.gz` after the earlier six archives.
`ORIGINAL_PAIRING_MANIFEST.json` binds every member. The sources are also visible
under `../descent/sources/`. The analytic proofs cite published inputs; they
are not represented as Lean proofs. The exact new determinant lemma is under
`../lean/TwoPrimePowerObstruction.lean`. For its clean-source replay, from the
packet root run:

```sh
python3 descent/sources/search2/original-gap-audit/replay_lean.py \
  --runner reproduction/run_lean.py --transport lean/Transport.lean
```

This rebuilds Transport before checking the new theorem. The runner respects
the shared runtime lock. An exit 75 is a busy runtime and supplies no proof
verdict. Each coefficient-twelve note gives a complete GP command and expected
stdout. Root receipts record actual independent runs with empty stderr.
The previous checkpoint publication receipt is included as well.

## Coefficient-two root class four

Extract `twist4-sources.tar.gz` after the earlier seven archives.
`TWIST4_MANIFEST.json` lists every entry. From the extracted source root,
run each replay with PARI/GP 2.17.2 and Python with NumPy:

```sh
python3 general/ratio2/twist4-certificate/replay.py --gp /path/to/gp
python3 c/ratio2-twist4-review/replay.py --gp /path/to/gp
```

Compare the first output to `general/ratio2/twist4-certificate/receipt.json`
and the second to `c/ratio2-twist4-review/verification.txt`. Both must exit
zero with empty stderr. The second replay regenerates its arithmetic files
and checks those as well. Root receipts record both actual complete runs.
The rootclass4 result is mathematical/CAS, not end-to-end Lean. It does not
exclude rootclass7 or settle the full coefficient-two case.

## Checkpoint eleven

Extract `local-reductions-and-gap-bounds.tar.gz` after the preceding eight
archives. `CHECKPOINT_ELEVEN_MANIFEST.json` lists every source and receipt.
Use PARI/GP2.17.2, Python3 and the previously recorded NumPy dependency.

```sh
python3 general/ratio2/twist7-certificate/replay.py --gp /path/to/gp
python3 c/ratio6/twist7-review/review.py --gp /path/to/gp
python3 c/ratio6/mask40/replay.py --gp /path/to/gp
python3 general/review6/review.py /path/to/gp
python3 search2/original-gap-powers/verify_gap_powers.py
```

Compare outputs to the corresponding frozen receipts. The pointed-saturation
and product-owner notes give their separate replay commands. All commands
must exit zero with empty stderr. Actual root receipts preserve timings,
source hashes and exact-output comparisons. Optional infinity witnesses are
research observations and are not premises of the complete exclusions.

## Checkpoint twelve

Extract `polynomial-height-and-global-structure.tar.gz` after the preceding
nine archives. `CHECKPOINT_TWELVE_MANIFEST.json` lists the exact sources,
receipts and their hashes. Python3, NumPy and PARI/GP2.17.2 are required.
The individual proof notes give portable commands; the root replay helper
records the actual local executable used and every exact-output comparison.

```sh
python3 search2/original-polynomial-range/verify.py
python3 search2/original-center-parity/verify.py
```

Run the Prym and class3 commands from their documented working directories.
Require zero exit status, empty stderr and exact output agreement. The
point-search packet is worker discovery evidence, not a root-replayed proof.
Magma inputs and transcripts are preserved with successful results, timeouts
and errors distinguished explicitly. GRH experiments imply no proof result.

## Checkpoint thirteen

Extract `prime-support-grid-and-exact-covers.tar.gz` after the preceding
ten archives. `CHECKPOINT_THIRTEEN_MANIFEST.json` lists exact sources and
receipts. The individual proof notes give the portable commands; use
Python3 and PARI/GP2.17.2. Eight root replay receipts record actual runs,
empty stderr and exact expected outputs. The root's extra covering-map
and prime-support audits are included. Discovery class-group calculations
are not premises for the explicitly supplied witnesses.

The large-height and prime-support claims require the mathematical proofs,
not just the finite controls. Magma timeouts and cancellations are recorded
as such. No unfinished calculation supplies a rank or pairing result.

## Checkpoint fourteen

Extract `complete-pairing-and-second-conic.tar.gz` after the preceding
eleven archives. `CHECKPOINT_FOURTEEN_MANIFEST.json` lists exact sources
and receipts. Python3 and PARI/GP2.17.2 reproduce the supplied arithmetic.
Seven root replay receipts cover the new results; the supplementary
odd-group sign proof has its own root run and independent controls.
The full pairing replay includes exact finite-place coverage, a separate
cyclic integer Jacobi check, rational real-sign certificates and a dyadic
norm-hyperplane check. The number-field work is not end-to-end Lean.

The coefficient-six norm timeout and known-zero control have their exact
scope recorded. Neither determines the still-unknown intended pairing.
The new projected-LCM theorems depend on the mathematical proof, not
on finite searches. The original problem remains open.

## Checkpoint fifteen

Extract `compact-covers-and-oriented-norms.tar.gz` after the preceding twelve archives. `CHECKPOINT_FIFTEEN_MANIFEST.json` lists all members. Six actual root CAS/Python replays, exact mathematical reviews, and two successful Lean receipts are preserved. The direct pair and reciprocal Magma timeouts are recorded as a failed discovery attempt.

## Checkpoint sixteen

Extract the fourteenth archive, trace-ideal-relations-and-compatible-projections.tar.gz, over the retained earlier sources. All members and hashes appear in CHECKPOINT_SIXTEEN_MANIFEST.json.

## Checkpoint seventeen

The fifteenth archive, units-transfer-and-conics.tar.gz, contains the signed S-unit products, checked ideal matrix, norm images and exact conic models. See CHECKPOINT_SEVENTEEN_MANIFEST.json.

## Checkpoint eighteen

The sixteenth archive, selmer-directions-and-pairing.tar.gz, contains the full finite Selmer computations, signed-direction sieve, compact representative, and the coordinate-free pairing proof and independent reviews. See CHECKPOINT_EIGHTEEN_MANIFEST.json.

## Checkpoint nineteen

The seventeenth archive, overlap-mod72-and-pairings.tar.gz, contains the signed mod-72 computation, local theta fibers, nodal arithmetic, three-power pole calculation and distinct elliptic pairing computations. See CHECKPOINT_NINETEEN_MANIFEST.json.

## Checkpoint twenty

The eighteenth archive, strict-characters-and-matching-covers.tar.gz, contains the strict-character explicit formula, unconditional bounds, Artin conductor and full finite matching calculations with their receipts. See CHECKPOINT_TWENTY_MANIFEST.json.

## Checkpoint 21

The nineteenth archive, mod216-and-nonzero-pairings.tar.gz, contains the signed modulo-216 and original-center computations, three independent nonzero pairing presentations, the joint norm calculation and the coefficient-six four-cover with their receipts. See CHECKPOINT_TWENTY_ONE_MANIFEST.json.

## Checkpoint 22

The twentieth archive, integral-basis-and-affine-depth-two.tar.gz, contains the full Jacobian basis transcript, archimedean height inputs, affine p-adic construction, independent modulo-216 review and genus-17 rational pullback with their receipts. See CHECKPOINT_TWENTY_TWO_MANIFEST.json.

## Checkpoint 23

The twenty-first archive, double-fifth-binomial-complete.tar.gz, contains the explicit height cutoff, rigorous high-precision periods, two integer lattice reductions, two endpoint enumerations and an independent conditional dyadic calculation with their receipts. See CHECKPOINT_TWENTY_THREE_MANIFEST.json.

## Checkpoint 24

The twenty-second archive, three-halves-fifth-binomial-complete.tar.gz, contains the complete three-halves proof, signed Jacobian basis, pole heights, 18,000-place periods, two integer lattices and integral-point enumeration with their receipts. See CHECKPOINT_TWENTY_FOUR_MANIFEST.json.

## Checkpoint 25

The twenty-third archive, disjoint-five-intervals-complete.tar.gz, contains all remaining five-term ratio proofs, the bounded-index argument, high-precision enclosures, independent root replays and finite enumeration with their receipts. See CHECKPOINT_TWENTY_FIVE_MANIFEST.json.

## Checkpoint 26

The twenty-fourth archive, all-six-term-lcm-repetitions.tar.gz, contains the complete six-term proof including the exact reduction in Lean, four elliptic models, eight lattices and two independent terminal enumerations with their receipts. See CHECKPOINT_TWENTY_SIX_MANIFEST.json.

## Checkpoint 27

The twenty-fifth archive, seven-term-and-all-shifts-to-sixty.tar.gz, contains all six seven-term/shift certificates including independent original-LCM enumeration, both merge receipts, and two new checked Lean files. See CHECKPOINT_TWENTY_SEVEN_MANIFEST.json.

## Checkpoint 28

The twenty-sixth archive, complete-seven-fifth-binomial-ratios.tar.gz, contains the final two fifth-binomial equations, independent enumerations and the seven-term rank checks. See CHECKPOINT_TWENTY_EIGHT_MANIFEST.json.

## Checkpoint 29

The twenty-seventh archive, kernel-overlaps-and-specialization-receipts.tar.gz, contains the kernel overlap recheck, arithmetic audits, generic pencil and specialized finite-field receipts. See CHECKPOINT_TWENTY_NINE_MANIFEST.json.

## Checkpoint 30

The twenty-eighth archive, seventeen-elliptic-specializations.tar.gz, contains the finite elliptic reductions at seventeen prime/coefficient pairs. See CHECKPOINT_THIRTY_MANIFEST.json.
