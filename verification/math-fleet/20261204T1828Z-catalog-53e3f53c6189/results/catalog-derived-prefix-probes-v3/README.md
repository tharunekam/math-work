# Independently accepted bounded physical-prefix pilot

[Run 47429000143](https://github.com/tharunekam/math-work/actions/runs/47429000143), job 145377016927, checked commit afb106d801b0ba4074f3659cfd6cad4d37fb2fc3. All 19 fresh modules and 116 expected reports passed. The independent reader passed all 23 receipt gates and verified the complete artifact. A separate immutable resource reader passed all eight charged-memory gates, covering every compiler and the final audit.

## Checked intervals and measurements

| Zero-based interval | Rows | Time (seconds) | Sampled charged peak (bytes) |
| --- | ---: | ---: | ---: |
| [60, 171) | 111 | 14.229829 | 2,841,243,648 |
| [28848, 29104) | 256 | 16.836686 | 3,174,133,760 |
| [53424, 53680) | 256 | 7.416897 | 1,419,575,296 |

The three independent probes cover 623 distinct rows. The final interval includes exterior-only collision pairs with full five-cell footprints preserved. The new clause-derived witness wrapper and generic scan-to-physical bridge also compiled.

The runtime validated the private cgroup v2 root, exact 6,442,450,944-byte hard limit, and 6,041,600,000-byte charged-memory threshold. All required measurements were present, serial ordering was observed, and no compiler recorded a new OOM event. Process RSS remains a separate diagnostic; it is not used as charged-memory usage.

Raw receipt: 76,476 bytes, SHA-256 50346597925d066a3ac1c1806edf7258c093f693abcc07e45217c9c8c01fa073. Artifact: 32,627,641 bytes, SHA-256 e2841a6a1aed0550a1b2fee07b7af1ecfcd1111fc38de300160823ec919171a1.

## Next obligation

The complete 215-block plan covers all 53,840 prefix rows, but only these three blocks were checked by this request. The full source design contains 248 generated modules, with 32 balanced symbolic joins; together with dependencies it requires 264 modules and 362 reports. Its separate full-run request and compact receipt reader are being prepared from the measured pilot.

This is accepted helper research. It is not a complete physical-prefix or official A214294 result. official_checked, full_root_accepted and publication_ready remain false.
