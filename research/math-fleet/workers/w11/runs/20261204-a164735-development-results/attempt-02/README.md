# Pinned ordinary Lean development results — attempt 02

Run: https://github.com/tharunekam/math-work/actions/runs/47249595661
Worker commit: `53a4f55efefe4cf3ada2d45c999c53603779ebd3`.

All six raw artifacts are preserved;282 original file checksums verified. These are ordinary development compilations, not official checker receipts. Every raw result retains `official_checked=false` and `coverage_complete=false`.

KnownFamily compiled successfully in5.173seconds with only the allowed axioms. The three adapter jobs reported actual Lean errors; their exact sources and full errors are preserved for targeted repairs. NoNineArithmetic timed out at600.020seconds and ClassifyEightArithmetic at600.037seconds, both without Lean output or an audit marker. A timeout does not refute either mathematical statement, but neither arithmetic certificate has been proved by this run.

Exact input sources, full diagnostics, per-file invocations, dependency/compiler identity, and original checksum manifests are preserved separately for each helper. The conditional adapters explicitly assume their arithmetic certificate; successful compilation would prove only those conditional implications. An error-recovery `sorryAx` report from a failed compilation is never accepted.

This results path is outside the workflow push filter, so archiving evidence alone does not rerun the experiment.
