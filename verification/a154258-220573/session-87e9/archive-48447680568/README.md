# Original A154258 stock replay archive

The unchanged existing reduction from PR [#220573](https://github.com/lefttosolve2/open-math-agents/pull/220573) passed the unmodified stock checker in [run 48447680568](https://github.com/tharunekam/math-work/actions/runs/48447680568), job 148815519473. This is a hosted checker result. The two sieve hypotheses and root conjecture remain open; it is not an upstream merge.

## Original evidence

[artifact.zip](artifact.zip) is the complete original 75,242-byte GitHub Actions artifact, including all 71 files. Its SHA-256 is:

```text
fd1773ea5d845579a44c6d2b98e2fdd756545f4ddd758bf5b6bc2d316dc24e89
```

The archive includes 70 original entries in [SHA256SUMS](SHA256SUMS), all verified before preservation. Eighteen key text files are also mirrored here byte for byte for direct review. [archive-index.json](archive-index.json) records every original file's byte count, SHA-256 and Git blob SHA, plus the raw text mirrors and transport provenance.

- [Raw receipt](receipt.json): all exact source pins, command arguments, exit codes, durations, input hashes and compiled prerequisite hashes.
- [Raw stock verdict](verdict.json): accepted reduction, exact theorem and target, statement guard and allowed axioms.
- [Original stock xtrace](stock-check.xtrace.log), [stdout](stock-check.stdout.log) and [stderr](stock-check.stderr.log).
- [Original prerequisite build stdout](prebuild-prerequisites.stdout.log) and [stderr](prebuild-prerequisites.stderr.log).
- [Prerequisite axioms](prerequisite-axioms.json) and [raw Lean audit output](prerequisite-axioms.stdout.log).
- [Original candidate](inputs/candidate/reductions/oeis-a154258.R1.H2.R1.H2.R1.lean), [source/toolchain manifest](manifest.json) and [Lean version](lean-version.stdout.log).

The genuine prerequisite build exited 0 in 16.812 seconds. The stock checker then exited 0 in 9.135 seconds. The target is `OMA.R_oeis_a154258_R1_H2_R1.H2`; the theorem is `OMA.R_oeis_a154258_R1_H2_R1_H2_R1.main`. The main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. Both prerequisite reduction mains depend only on `propext`.

The prerequisite log retains the original warning that `OMAStatements/S_oeis_a154258.lean:25:8` uses `sorry`. That declaration is the canonical root statement placeholder, not the submitted reduction. The original candidate remains unchanged, with no source placeholders. All warnings and raw logs are preserved.

## Exact replay pins

| Input | Pin |
| --- | --- |
| Harness | `aba867b04e320ed1031b8c0406976c06255abaa6` |
| Candidate fork commit | `459227542fcd2cd9451f40746641c289a05c4417` |
| Candidate Git blob | `477cf6600da046c1543d55c1a7f18badc7afef40` |
| Candidate SHA-256 | `985262b36e28fca4247196a9ef1f365f2840ceaff3a9e23557f34eef190c6884` |
| Canonical checker/prerequisite commit | `72e388a5c56bdbe581eaa1f0def4b9f5aadcd356` |
| Lean | `4.33.1` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

No BSD source participates in this isolated replay. The original source and attribution of both BSD proofs were left untouched.

## Recheck the preserved artifact

After downloading this directory:

```sh
echo 'fd1773ea5d845579a44c6d2b98e2fdd756545f4ddd758bf5b6bc2d316dc24e89  artifact.zip' | sha256sum -c -
unzip artifact.zip -d original
(cd original && sha256sum -c SHA256SUMS)
```

The separate read-only [archive workflow 48451309800](https://github.com/tharunekam/math-work/actions/runs/48451309800) was queued when this directory was prepared. It only retrieves this existing artifact and does not run Lean. The complete bytes in this commit were recovered through a fresh authenticated connector download and an in-memory local validation, without waiting for that archival job. This did not rerun the proof.

Session: `sess-20261210-010820-87e9`.
