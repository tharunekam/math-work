# Preserved prefix pilot v2 process-RSS failure

[Run 47425535031](https://github.com/tharunekam/math-work/actions/runs/47425535031), job 145364932576, checked commit 824688d59f4a8339063f9dc4a50ff5de07f0908c. The full artifact passed independent integrity verification; whole-request acceptance correctly failed.

Geometry35 and Component35Review again stopped before any new proof ran. Their sampled VmHWM values were 6,342,984 and 6,605,784 KiB after about 2.218 seconds, exceeding the 6,000,000-KiB process threshold. Both exited -15 with process_rss_limit, no compiler errors, and zero recorded cgroup max/OOM events. All new wrapper, bridge and interval modules were skipped; only 16 reports were available.

The v3 follow-up measures charged container memory directly. It requires a private cgroup v2 root, validates numeric memory.max = 6,442,450,944 bytes, and enforces memory.current <= 6,041,600,000 bytes (5,900,000 KiB), with no measurement fallback. VmHWM and RssAnon are recorded as diagnostics. The 6-GiB hard cap, all 19 Lean source records, intervals, time caps and serial policy remain unchanged. Missing required memory measurements reject compilation.

Artifact: 30,798,668 bytes, SHA-256 fad90d2c69ae537e855c47e3ed410f5b9a5f80c0fc3e657eb998e1b398cd070f. The exact raw receipt and its byte/hash binding are preserved beside this note.

This result supplies no timing or memory evidence for the new interval proofs. No new theorem is accepted from it. official_checked, full_root_accepted and publication_ready remain false.
