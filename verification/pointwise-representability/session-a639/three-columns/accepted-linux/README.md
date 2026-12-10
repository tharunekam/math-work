# Uniform prime-three columns: accepted Linux evidence

Session `sess-20261210-0037-a639`. The exact `lemmas.SunThreeColumnsA639` module from commit `8f779d609c3be23064ef2a0b8ef692114f394dd1` passed all eight recorded commands in [GitHub Actions run 48456995145](https://github.com/tharunekam/math-work/actions/runs/48456995145), job `148847492761`.

For each fixed input and second coefficient 1 or 4, the result supplies the same duplicate-free list of second exponents below 9 throughout the feasible first-exponent window beginning at 2. The list has length 2 when the input is 1 modulo 3, and length 9 otherwise. Each selected feasible residual is either indivisible by 3, or divisible by 9 but not by 27.

This checks the prime-three helper only. It does not prove a simultaneous survivor, the remaining prime classes, or the registered Sun conjecture.

## Execution and independent validation

- Source Git blob: `94583576b3ab80f5ae834238effc0b4e64af036f`.
- Exact harness Git blob: `03a5f9f01f6b19900eb891e63b1fcdb1375746b1`.
- Lean 4.33.1 release commit: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Strict compile: exit 0, 0.613 s, empty stdout and stderr. Both implicit-binder options were disabled and warnings were fatal.
- Named audit: exit 0, 0.251 s. All six type reports and six axiom reports were independently reparsed and line-checked. The only axioms used belong to the approved set `propext`, `Classical.choice`, `Quot.sound`.
- Fresh kernel replay: exit 0, 56.536 s. The separate official `leanchecker --fresh --verbose lemmas.SunThreeColumnsA639` process explicitly identified the intended module. It uses Lean's own kernel, not an external implementation.

The original complete artifact `artifact.zip` (GitHub artifact ID `16359642739`) is 83,073 bytes. Its SHA256 is `d0b58b868fdb9e50a9ab5650fad064f24913634b9dd580497a0ad818ccfb5674`. The archive passed a full digest and ZIP integrity check before extraction. The original unmodified 24 members, including the compiled object, are also present at their original relative paths.

`receipt.json` is the original raw runner receipt, SHA256 `5ddbcfa0f6945b21e16f58d56d9dd299e043823947d05c46e8e56d828b6aac7e`. `independent-audit.json` records the separate source, command, working-directory, raw-log, object, signature and axiom checks. `artifact-member-hashes.json` lists every member by Git blob and SHA256. `job.log` and `artifact-metadata.json` retain the original job log and GitHub artifact metadata.
