# Full catalog RUP v1: failed pilot, exact evidence preserved

Run: https://github.com/tharunekam/math-work/actions/runs/47412713856
Source: 232516957d963249fbf49c7a90532dbdb1892476

The full request did not pass. The 256-step pilot was killed with exit -9 after 46.697 seconds. The process peak RSS was 7,672,632 KiB and the cgroup OOM/oom_kill counters increased from zero to one. No Lean compiler error was emitted. All ten remaining proof groups and the final refutation assembly were skipped. The original 19,836-step catalog refutation is still not kernel accepted.

Eight modules were reused from the independently verified successful probe artifact. Their source, compiler output and object hashes were checked against that prior artifact and receipt. They were not freshly compiled. The independent audit compiled successfully and reported the expected 12 permitted inherited declarations; 80 fresh declarations were missing as expected after the failed pilot.

The exact 37,611-byte receipt has SHA256 d294c1adb3a747a4ec0af6a21ae7315dfbc0e8e54f5387d8abff32d52bc351c2. The actual 69,652,071-byte artifact ZIP has SHA256 0a125837665f960c14304050c15c9d6f9efb62c20c1f4543e9a82cb5f8b6f06a. The dedicated failure artifact reader independently verified its bytes, all source/log/object identities, all inherited evidence against the pinned prior receipt and member manifest, the partial 12-report audit, and the observed OOM counter increase. It is explicitly incapable of accepting a new proof. The generic receipt recovery reader preserves and correctly rejects this failed request; it is not a mixed-reuse success checker.

The raw records and full per-member hash inventory are durable here. Actions artifact 15883072159 expires 2027-03-04. Large reproducible objects are retained in that artifact rather than duplicated in Git.

The successor request performs only two sequential 32-step resource pilots: one heaviest block and a module containing eight heavy blocks. It has an explicit process RSS abort guard and the same 6 GiB container limit. A full scan can be scheduled only after actual pilot measurements support it.

helper_check_passed: false
concrete_catalog_refutation_kernel_checked: false
official_checked: false
full_root_accepted: false
publication_ready: false
