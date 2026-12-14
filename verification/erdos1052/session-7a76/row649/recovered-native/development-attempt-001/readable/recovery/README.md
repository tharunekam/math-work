# Recovered original row649 native failure

This archive preserves the exact 74 files listed in the pre-outage failure index, plus that unchanged index itself. Every recorded length and SHA256 was verified, and all original command stream/source hashes match. No Lean command was rerun during recovery.

The original development attempt remains failed: Cursors and Segment00 through Segment08 compiled, then Segment09 exited with signal 9 after 21.330593 seconds. Its output streams are empty, no timeout fired, and no RSS samples were recorded. The cause is unknown.

Postfailure files are separated explicitly. The midpoint generator and empty streams survived; midpoint09.json and a completion receipt do not exist. Resuming the old tool session failed at the executor transport layer, so its process exit status remains unknown. The current process listing sees only the new invocation namespace.

The original snapshot omitted the top-level reused PureNumericDefault.olean. The recovered object is included separately and matches the exact original dependency-reuse receipt. The referenced successful row607 receipt authenticates that reuse only; it is not a verification result for row649.

The hosted reconstruction is a distinct new run. This recovered archive does not modify its frozen controls or constitute row649 proof acceptance. All original source and evidence files remain unchanged on disk.
