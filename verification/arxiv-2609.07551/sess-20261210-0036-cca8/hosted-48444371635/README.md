# Independently verified current-stock axial packet

Run [48444371635](https://github.com/tharunekam/math-work/actions/runs/48444371635), job [148804025289](https://github.com/tharunekam/math-work/actions/runs/48444371635/job/148804025289), completed successfully. The independent native archive audit also completed successfully.

Both claimed conditional reductions and the corrected axial H2 proof are accepted by the unchanged current stock checker. Their real guard acknowledgements, random nonce positions, exact named axiom reports and zero exits were checked from the original full Bash xtrace and compared with the archived Lean JSON. Only propext, Classical.choice and Quot.sound occur. Reducers have zero warnings; axial has115 warnings preserved under stock policy.

`independent-audit-summary.json` is a summary of the native auditor's successful returned JSON. It includes observed parsed guard and axiom messages and verified verdict-field projections. It is deliberately not labeled as the raw verdict files.

Full original raw evidence is authenticated [artifact16354689873](https://github.com/tharunekam/math-work/actions/runs/48444371635/artifacts/16354689873):18,242,617bytes,61members, SHA-256 `804992c6f47556e6b0cf085341532150f6fcdb74ebaa29dbf86ffe5e76bc0f3a`. It retains all3complete verdicts, stdout/stderr/xtrace, full Lean messages, command/exit records, compiler/dependency receipts and exact sources/trusted inputs. `job.log` is the complete decoded GitHub job log returned by the connector.

The later compact-archive operation was blocked by executor transport loss, first a45-second recovery timeout and then502BadGateway. No source or raw verdict bytes were reconstructed. The compact raw subset can be added when execution recovers; no proof rerun is needed.

Reproduce the independent audit with the complete downloaded original ZIP:
```bash
python3 audit-artifact.py --zip original.zip --metadata metadata.json \
  --config ../config.json --formal-manifest original-formal-lake-manifest.json \
  --output audit-output
```

The source candidate is `ab18c6139a20451832801422709a60f1020eafab`, based directly on `2121a16b77048972ce4e09fdd425d14532a0b735`. Harness: `e0a565d961edba44edb4b468c148a103daf29673`. All four source objects, thirteen trusted inputs and nine original dependency pins matched. The summary records every source link and digest.

Original mathematics: JD Jones; catalog adaptation: W100. Preserve prior repairs, all21 original contributions, and original signed queue positions. Parent64510 remains an existing separate filing and checking-only prerequisite. This receipt performs no upstream filing and makes no claim that the dependent chain has landed on main.
