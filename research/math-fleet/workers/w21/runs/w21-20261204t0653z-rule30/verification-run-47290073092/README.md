# Rule 30 second research run — resource diagnosis and source errors

Run: https://github.com/tharunekam/math-work/actions/runs/47290073092

The canonical import-only baseline exceeded the original 6144 MiB cap. The recorded runner had 15983 MiB of physical memory; the candidate compiler was then limited to 12288 MiB, retaining the configured host reserve.

WitnessTransport.lean compiled with exit zero in 4.872 seconds. TwoSidedWitness.lean returned ordinary Lean errors: unparenthesized Boolean conjunctions had parsed differently from the intended equality, and simplification normalized integer indices before applying two local rewrite hypotheses. No final type/axiom guard ran, so no checked-declaration acceptance is claimed yet.

All 49 original artifact files and their original 48-entry SHA256SUMS are retained verbatim. Root independently verified all manifest hashes. The full job log and independent review are also archived. The corrected source is separately checkpointed under unverified/TwoSidedWitness.lean; the next substantive run must check it and all requested declarations.

The full upstream problem is unresolved. This receipt is a research/debugging record, not an official OMA verdict.
