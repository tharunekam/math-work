# Bounded component certificate checks

The original native Windows job 145860908360 accepted the component calculus and Cases 1 through 7 with Lean 4.33.1 and warnings treated as errors. Case 8 reached its 5,400-second process limit. Cases 9 and 10 were unreached. The complete original log is archived in ../../../verification/windows-components-47579644661.log.

This directory partitions the exact archived Case 8, 9 and 10 certificates. The parser round-trips each original certificate byte-for-byte, checks every separating cut, residue branch and terminal diameter band, and checks that the partition covers every terminal site exactly once. The generated modules use the accepted calculus and ordinary kernel computation.

The original attaining-witness and global-translation suffix of each file is copied byte-for-byte. The final declarations retain the original names, hypotheses and conclusions. The generated domains are transparent filtered subsets of the original normalized support.

| Gap | Diameter | Certificate modules | Terminal sites | Largest certificate part |
| --- | --- | --- | --- | --- |
| 8 | 1479 | 6 | 775296 | 174586 |
| 9 | 3454 | 32 | 4570114 | 187152 |
| 10 | 4423 | 79 | 12354218 | 195410 |

The gap-5 smoke check exercises both cut and residue composition. It has 14 frontier theorems and two internal joins. Each hosted job checks this smoke case before its assigned larger case.

## Reproduction

From the repository root, run the generator against the exact archived sources.

```sh
node --max-old-space-size=256 research/math-fleet/workers/w843/late-primes/admissible-components/sliced/generate.mjs research/math-fleet/workers/w843/late-primes/admissible-components/kernel /tmp/w843-sliced-reproduced
```

Compare every generated source and manifest byte with this directory's generated files. The hosted checker performs this comparison before installing the official, hash-pinned Windows Lean release.

Each certificate part uses at most 200000 terminal sites. Each module contains at most 64 frontier theorems and at most 200000 terminal sites in total. The checker limits each compiler process to 1800 seconds and archives every actual command, source digest, compiler output, axiom report and compiled object. The matrix has independent jobs for gaps 8, 9 and 10.

## Current verification

The exact-source integer replay and source-token gate passed. The generated Lean declarations await the ordinary kernel. An independent source review checked the smoke case's thirteen residue branches and cut composition. Its empty finite-index tail is explicitly eta-expanded for the dependent motive. The native executor returned HTTP 502 during the attempted local Python and Node syntax preflight. The hosted checker will perform fresh source reproduction and compilation.

The root Erdős 687(iii) statement remains open.
