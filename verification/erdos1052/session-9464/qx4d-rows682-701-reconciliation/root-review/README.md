# Exact original Qx4d rows682 and701: root authentication

The actual original Lean jobs passed; this session authenticated their complete original text transports, exact commands, source and selected-runtime identities, raw axioms, and full literal cursor states, then attached the unchanged credited sources. The root auditors passed4825 and5543 checks; the existing row682 collector passed74 independent binding checks. A separate exact attachment audit passed1236 and1299 checks. No Lean rerun or proof edit occurred.

The authoritative receipt is ../acceptance.json. Original full evidence is ../row682/ and ../row701/. The original native command lines, compiler version, full clean streams, actual successful exit codes, inputs and resource samples are preserved in each export/complete/proof/ subtree. Historical source_commit:null is unchanged.

## Root auditor replay

These files are the exact Python sources actually executed in the original reconciliation; actual-execution.json records the commands and exit0 results. The following staging instructions copy authenticated inputs into a temporary directory and rerun only the read-only audit. The staging example itself was not separately executed during this reconciliation.

```python
import json, pathlib, shutil, subprocess, tempfile
base = pathlib.Path("verification/erdos1052/session-9464/qx4d-rows682-701-reconciliation")
root = base / "root-review"
tmp = pathlib.Path(tempfile.mkdtemp(prefix="qx4d-receipt-audit-"))
for name in ["audit.py", "decode.py", "audit_collector.py", "metadata.json", "expected.json"]:
    shutil.copyfile(root / name, tmp / name)
for row, rel in [(682, "row682/transport/original-proof.log"), (701, "row701/transport.log")]:
    raw = (base / rel).read_bytes().decode("utf-8")
    (tmp / f"row{row}.log.json").write_text(json.dumps(raw) + "\n", encoding="utf-8")
for source, target in [
    ("row682/collector/acquisition.json", "row682-collector-acquisition.json"),
    ("row682/collector/reconciliation.json", "row682-collector-reconciliation.json"),
    ("row682/frozen-controls/reconcile.py", "row682-reconciler.py"),
    ("row682/frozen-controls/fetch_and_reconcile.py", "row682-collector-wrapper.py"),
]:
    shutil.copyfile(base / source, tmp / target)
subprocess.run(["python3", str(tmp / "audit.py")], check=True)
subprocess.run(["python3", str(tmp / "audit_collector.py")], check=True)
```

The actual original row682 hosted collector downloaded and hashed the two proof ZIPs and their native bodies. This local root review authenticated its bound report and original raw evidence; it did not download those ZIPs or SDK bodies. Row701 native objects remain in the original archive with authenticated index/replay receipts. No fresh transitive replay or whole-H3/root/stock/upstream conclusion is asserted. The existing assembly owner can use the exact .closed endpoints listed in ../acceptance.json.
