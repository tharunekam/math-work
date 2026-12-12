# Authenticated A325480 offset2 diagnostic failure

Session: `sess-20261211-2248-l8f5`. This bundle records actual hosted execution; it is not a proof submission.

Run [48904150511](https://github.com/tharunekam/math-work/actions/runs/48904150511), job `150402569533`, executed commit `03deb67082c22d1ab1963a0fc7219e6970845b48`. GitHub artifact `16585003937` has 5,620,384 bytes and independent API SHA256 `91572bd0fdf6e7062231d7d7d9287ddec43646d101363da8c9cc026432e5b704`; downloaded ZIP bytes matched.

The separately typed fourteen-module failed-run prefix authenticated successfully. Its exact successful source/object/sidecar/receipt/log identities, the original failed G00Result, and the earlier thirteen-module lineage were preserved and compared with the independently authenticated third-run artifact. Four canonical ancestors have original compiler-only acceptance; the other ten prefix modules have strict compiler and independent kernel replay records.

The synchronous original-proposition kernel diagnostic then failed with compiler exit 1 after 41.465 seconds under `-M12000`, `-DElab.async=false`, and `-DwarningAsError=true`. Its complete 337-byte stdout is retained under `diagnostic-raw/`. The concrete exception is:

```text
Owner36Offset2KernelDiagnosticL8f5.lean:40:2: error: (kernel) excessive memory consumption detected
```

The raw compiler subsequently printed recovery `sorryAx`; that theorem is rejected. There was no harness timeout, no recursion diagnostic, and stderr was empty. Before the run, the actual runner reported 15 GiB RAM total, 14 GiB available, and 3 GiB swap.

A separately invoked optional `#eval` compiled with exit 0 after 7.078 seconds and printed `true`. This is computation only. The diagnostic theorem, original G00Result, complete seed25, and registered H2 are all **unaccepted**. The evidence identifies the original masked error as a kernel memory-limit failure; it does not prove the certificate theorem.

`audit.json` records the independently performed evidence checks. The current workflow and nine uploaded driver/authenticator/request/source files were compared byte-for-byte to the exact launch Git tree. Raw inherited compiler/kernel records and failure provenance are included. The large canonical source files and native object binaries remain in the digest-bound original GitHub artifact and are not duplicated in this compact bundle. External Lean library hashes were measured by the exact hosted runtime checker; those external binaries were not downloaded or rehashed locally. No local Lean execution was claimed.

`SHA256SUMS` covers every retained bundle file except itself. `github-artifacts.json`, `github-jobs.json`, and `github-commit-runs.json` are connector responses retrieved independently after completion. The full job log is retained alongside a bounded resource/error excerpt.
