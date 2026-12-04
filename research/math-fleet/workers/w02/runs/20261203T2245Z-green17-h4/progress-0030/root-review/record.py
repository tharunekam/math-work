"""Record the root's independent replay and review of the immutable outer ledger.

The two commands were run by root and both exited zero on 2026-12-04 UTC.
This receipt records those results; it is not a Lean or whole-target verdict.
"""
from pathlib import Path
import datetime
import hashlib
import json

HERE = Path(__file__).resolve().parent
GREEN = HERE.parent
OUTER = GREEN / "lookahead/hitting/outer-audit"
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

snapshot = OUTER / "snapshot-0015"
manifest = json.loads((snapshot / "SHA256.json").read_text())
for name, expected in manifest.items():
    assert digest(snapshot / name) == expected
batch = OUTER / "replay-batch/batch-0018"
index = json.loads((batch / "index.json").read_text())
assert digest(batch / "original-geometric.bin") == index["blob_sha256"]
assert digest(snapshot / "obligations.json") == index["obligations_sha256"]
assert len(index["entries"]) == 118
assert len({r["ledger_index"] for r in index["entries"]}) == 118

report = {
    "recorded_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "reviewer": "/root",
    "scope": "Independent execution of the frozen partition/RUP replay and original-clause geometric verifier, plus source review",
    "original_cnf_sha256": digest(GREEN / "certificate/h4.cnf"),
    "frozen_manifest_sha256": digest(snapshot / "SHA256.json"),
    "frozen_obligations_sha256": digest(snapshot / "obligations.json"),
    "geometric_certificate_sha256": digest(batch / "original-geometric.bin"),
    "geometric_index_sha256": digest(batch / "index.json"),
    "replay_commands": [
        {
            "command": "python resume/green/lookahead/hitting/outer-audit/replay_frozen.py snapshot-0015",
            "script_sha256": digest(OUTER / "replay_frozen.py"),
            "exit": 0,
            "verified_exhaustive_partition": True,
            "external_obligations": 488,
            "open_cubes": 2,
            "original_RUP_discharged": 18,
            "full_refutation": False,
        },
        {
            "command": "python resume/green/lookahead/hitting/outer-audit/replay-batch/verify.py batch-0018",
            "script_sha256": digest(OUTER / "replay-batch/verify.py"),
            "exit": 0,
            "original_geometric_refutations": 118,
            "certificate_bytes": 234282,
            "branches": 25764,
            "forced_steps": 60704,
            "terminal_contradictions": 30673,
            "complete_outer_refutation": False,
        },
    ],
    "source_review": [
        "Every positive branch selects an unhit original positive clause and partitions all available red choices by their first red cell.",
        "Red placement propagates the original negative pairs and three-term progression clauses; original blue units and all signed guards are included.",
        "The certificate parser consumes the exact complete tape and rejects malformed edge IDs, contradictory red placement, duplicate guards, and mismatched hashes.",
        "The partition replay reconstructs the full pending cover; an exhausted search log remains a proof obligation until an independent refutation is available.",
        "The 18 RUP discharges use only original-clause IDs and each terminates in an empty clause under its signed cube.",
        "No Python or native solver result is promoted to a Lean kernel verdict.",
    ],
    "full_H4_proved": False,
    "official_H4_checked": False,
    "conditional_eight_final_kernel_verified": False,
}
(HERE / "review.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"review": str(HERE / "review.json"), "sha256": digest(HERE / "review.json")}))
