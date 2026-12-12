# Authenticated A325480 offset2 diagnostic proof

Session: `sess-20261211-2248-l8f5`. This bundle establishes the exact original offset2 decision proposition in the diagnostic module. It does not establish the original Result module, complete seed25, or registered H2.

Run [48905605937](https://github.com/tharunekam/math-work/actions/runs/48905605937), job `150407598736`, executed commit `2d53bf4f750ad0b508b4799789e3e05dd4598012`. GitHub artifact `16585817820` has 5,799,504 bytes and independent API SHA256 `1385e97301bf13fd83adc06341396f2d5e0d6cf27b03edb408e3316d549cf927`; downloaded ZIP bytes matched. The job and all verification steps completed successfully.

The exact reviewed original proposition source compiled under `-j1 -M24000 -DElab.async=false -DwarningAsError=true`. The resulting `A325480Modular.AnchorCertificate.Offset2KernelDiagnosticL8f5.offset2Decision` recursively depends only on `propext`, `Classical.choice`, and `Quot.sound`. An independent stock `leanchecker -v Owner36Offset2KernelDiagnosticL8f5` then exited zero and printed the exact replay line. Both stderr streams are empty. There is no recovery admission or custom axiom. The compiler's stock kernel auxiliary uses the original decidable expression and original 933-bit word; the source/type were unchanged from the earlier failed diagnostic.

| Actual native command | Exit | Seconds | Peak RSS (KiB) |
| --- | ---: | ---: | ---: |
| Strict diagnostic compiler | 0 | 40.252 | 13,148,804 |
| Independent kernel replay | 0 | 38.852 | 13,011,076 |
| Separate optional `#eval` compiler | 0 | 3.075 | 7,146,844 |

The prior `-M12000` diagnostic failed with the actual kernel exception `excessive memory consumption detected`; this resource-only retry added a larger compiler allowance and sixteen GiB of disposable-runner swap. The runner reported 15 GiB RAM and 18 GiB total swap after setup. Compiler and replay peak RSS were about 12.54 and 12.41 GiB respectively. Raw `/usr/bin/time -v` files are retained and individually hashed. GNU timeout imposed a 1800-second deadline with a 30-second kill grace. The optional `#eval` also returned `true`; its role remains computation only.

The separately typed fourteen-module failed-run prefix authenticated before execution. Its exact source/object/sidecar/native-receipt/log identities and two generations of original failure lineage were preserved and compared with the independently authenticated third-run artifact. Four canonical ancestors carry original compiler-only records; the other ten prefix modules carry strict compiler plus independent kernel records. Their original `-M12000` commands remain unchanged.

`audit.json` records independently performed evidence checks, and `diagnostic-summary.json` plus `diagnostic-raw/` preserve the actual hosted outcome. The current workflow and nine uploaded driver/authenticator/request/source files were compared byte-for-byte to the exact launch Git tree. Large canonical sources and native objects remain in the digest-bound GitHub artifact; this compact bundle retains their measured inventories. External Lean library hashes were measured by the authenticated hosted driver and were not rehashed locally. No local Lean execution was claimed.

The flags `original_result_accepted`, `seed25_accepted`, and `registered_H2_proved` remain false. The full seed and exact registered theorem require their own original module and assembly checks.

`SHA256SUMS` covers every retained bundle file except itself. `github-artifacts.json`, `github-jobs.json`, and `github-commit-runs.json` are independently retrieved post-completion connector responses.
