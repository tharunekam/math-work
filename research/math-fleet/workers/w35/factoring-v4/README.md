# q7321 bounded ECM v4 packet (draft)

This packet is prepared for parent and independent review. It has not been
published or launched. Place workflow.yml at
.github/workflows/math-fleet-w35-factor-v4-q7321.yml and the other packet files
under research/math-fleet/workers/w35/factoring-v4/ only after review.

## Exact bounded scope

Only q7321 is searched. The 64 global lane IDs alternate L on even IDs and M on
odd IDs, giving 32 lanes per cofactor and interleaved matrix coverage. Lane j
uses exactly 16 sigmas 8000000+1000*j through 8000015+1000*j. Thus there are at
most 1024 curves; every seed is distinct globally and outside all prior hosted
and local search blocks. These are fresh curves, separate from saved-stage1
v3 extensions.

Each curve requests B1=1000000, B2=1000000000 and 128 MB maximum stage2 memory.
A curve is limited to 360 seconds; each script, including source download/build,
is limited to 6000 seconds, and each job to 110 minutes. The single 64-entry matrix
permits at most 16 simultaneous jobs. Global-budget exhaustion explicitly records
uncompleted and unattempted sigmas; it does not claim all 16 curves finished.

## Unchanged numerical verification

The runner is a narrow adaptation of the independently reviewed v3 engine.
Source URL/hash, build options, exact input arithmetic, positive numerical
control, executable/config receipts, independent factor verification, raw logs,
stage1 residue/checkpoint retention and status distinctions remain unchanged.
Every proper factor is checked against both the exact cofactor and 2^14642+1
before the job stops. A malformed optional checkpoint cannot suppress a valid
factor. Whole-input GCD is distinguished from a proper factor. Primality is not
claimed by the factoring engine.

The workflow has read-only repository contents permission, uses the immutable
triggering commit and pinned checkout/artifact actions, and always attempts
checksums and artifact upload. It performs no claim update, publication, or
upstream merge. The parent monitors verified witnesses and cancels the remaining
workflow when the mathematical exclusion is accepted; no API credential or
automatic cross-job cancellation authority is added to this read-only runner.

The exact matrix and seed ranges are frozen in manifest.json and checked by the
CLI before a run. Run `python3 run.py --manifest manifest.json --validate-all`
for the local input/matrix validation only. This does not launch ECM or verify
a Lean theorem.
