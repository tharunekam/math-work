# Authenticated 53-kernel half-exponent density proof

Session `sess-20261210-0037-a639` authenticated and archived the completed
[original run 48131897228, job 147709987403](https://github.com/tharunekam/math-work/actions/runs/48131897228/job/147709987403).
All 27 recorded application commands exited zero: staging and building the
canonical parent, compiling 12 working modules, independently replaying each
module, and auditing the two final theorem names.

This closes the previously outstanding receipt-authentication task for the
existing research application. The proof source is unchanged. The original
implementation and verification belong to session `sess-20261208-0624-a091`;
the source retains @lettucrisp's canonical residue and Aurifeuillian arguments
from upstream #51516 and #82358. No new proof, workflow run, PR, or credit claim
was created by this authentication.

## Exact mathematical result

The [application source](sources/working/ErdosHalfExponentDensity.lean) defines
`realizedHalf m` by the existence of a natural number `n` satisfying all of:

- The original `Erdos1052.IsUnitaryPerfect n`.
- For every prime `p`, being an odd prime with `p^2 ∣ n` is equivalent to
  `p = 53`.
- `padicValNat 2 n = 2 * m`.
- `m % 2 = 1`.

The two audited final theorems are:

| Theorem | Checked source conclusion |
| --- | --- |
| `BinaryCofactorDensity.allowed_half_exponent` | For a unitary perfect number in the unique-repeated-odd-prime-53 family, with binary valuation congruent to 2 modulo 4, every divisor of its half-valuation is 1 or 3 modulo 8. |
| `BinaryCofactorDensity.realized_half_density_zero` | For every natural `k`, some threshold `T` satisfies `k * ((List.range X).filter realizedHalf).length ≤ X` for every `X ≥ T`. |

The second theorem gives the integer reciprocal-epsilon formulation of natural
density zero. It does not establish finiteness of these half-exponents or
finiteness of all unitary perfect numbers. The original Erdős 1052 conjecture
remains open. No separate Mathlib real-limit or density declaration is asserted.

The exact declarations and the defining predicate are preserved in the source
and summarized in [authentication.json](authentication.json). The original
named audit contains `#print axioms` for both names; it does not contain a
separate `#check` transcript. The type evidence is the exact immutable
declaration in the source that successfully compiled.

## Compiler and kernel evidence

| Check | Original result |
| --- | --- |
| Exact research source | `4b26a28f06df110ea83dad7ad5369745540c9e40`; all 12 source blobs and SHA-256 digests independently recomputed. |
| Application source | Git blob `02fc432e6b58a465cb8b51fd98ca5a6596be4bb6`, 4,235 bytes; SHA-256 `ce554e1c8456f0b2944d075ac90d92e63221488df05bb9d6232fdc6b429769fd`. |
| Canonical parent base | `29bbc75a258897458ffe4845d25150294293815c`; all 18 recorded canonical input paths independently checked, including the application's complete 11-module canonical import chain. |
| Lean | Native Windows Lean 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474`; the original installer verifies all nine package revisions. |
| Strict working-module compilation | 12 commands, each `lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/MODULE.olean MODULE.lean`, exit 0. |
| Independent module replay | 12 commands, each `lake env leanchecker -v MODULE`, exit 0, with its exact `replaying MODULE` marker. |
| Final named axiom audit | Strict Lean command exited 0; both exact theorem names report precisely `propext`, `Classical.choice`, and `Quot.sound`. |

The actual replay command has no `--fresh` option. This packet claims ordinary
module replay only. The original artifact contains no `.olean` files or object
hashes; it preserves the source bindings and the immediate compile/replay
command sequence.

The canonical dependency builds retain their upstream style and copyright
warnings. The 12 working modules compile with warnings treated as errors;
their compiler logs contain only deliberate axiom-print output. The two final
axiom reports exclude `sorryAx` and every nonstandard axiom. The pinned Formal
Conjectures source still contains its open problem placeholders, which these
audited results do not use.

## Original semantic bindings

The original [Formal Conjectures definition](semantic-bindings/FormalConjectures-Erdos1052.lean)
defines `IsUnitaryPerfect n` as the sum of the proper unitary divisors being
`n`, together with `0 < n`. The proper unitary divisors are the divisors in
`Finset.Ico 1 n` coprime to `n / d`.

The original [Mathlib valuation definition](semantic-bindings/Mathlib-MaxPowDiv.lean)
defines the root `padicValNat` using `Nat.maxPowDvdDiv`. Its
[multiplicity equivalence](semantic-bindings/Mathlib-PadicVal-Defs.lean) is
preserved from the same exact Mathlib revision. The source uses these original
declarations. The 12 working files introduce no replacement of them and contain
no `sorry`, `admit`, custom axiom declaration, or unsafe definition.

The application's complete canonical source closure is copied under
[sources/canonical](sources/canonical), and its 12 working modules under
[sources/working](sources/working). These source copies were recovered from the
exact immutable commits and matched against the original run's bindings.

## Durable evidence

The [complete original ZIP](original-artifact.zip) is 85,895 bytes, SHA-256
`8d85669e853f3ea87601f00e26fe04e02d1d08ad3ec497ff6b0e426c144788c1`.
Its digest matches the GitHub artifact record for artifact `16254841955`.
All 110 member CRCs and SHA-256 digests were checked. The
[complete original job log](original-job.log) is preserved without alteration.

The [original accepted receipt](artifact/application/accepted.json),
[source bindings](artifact/application/sources.json),
[named audit source](artifact/application/Audit.lean), and
[named axiom output](artifact/application/named-axioms.log) are extracted
byte-for-byte. Each module's compile/replay command JSON and log are likewise
available in `artifact/application/`. The large canonical build logs remain
intact in the original ZIP; [artifact-manifest.json](artifact-manifest.json)
records every member's byte count and SHA-256 digest.

[authentication.json](authentication.json) gives this independent review,
including all 27 application commands and the exact limitations.
[packet-index.json](packet-index.json) binds every archived payload file.
The original pinned workflow, driver, shell, installer, and staging tool are
preserved under `harness/`.

The archive also contains the original three registered terminal-check records
from that job. Their existing publication and credit tracking remain separate.
This packet changes only the owned verification directory; the root session
reconciles the shared ledger.
