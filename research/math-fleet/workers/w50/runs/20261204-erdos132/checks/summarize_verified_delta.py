import gzip
import hashlib
import json
from pathlib import Path

root = Path("open-batch-result")
report = json.loads((root / "summary.json").read_text())
targets = set(["proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H1.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H2.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H3.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.H4.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.lean","proofs/Erdos107.erdos_107.R1.H1.R1.H2.lean","proofs/Erdos107.erdos_107.R1.H1.lean","proofs/Erdos107.erdos_107.lean","reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1.lean"])
second = "proofs/erdos-132.R2.H1.R1.H1.lean"
matches = {}
independent = {}
with gzip.open(root / "pr-paths.jsonl.gz", "rt") as source:
    for line in source:
        row = json.loads(line)
        paths = set(row["paths"])
        if hits := sorted(targets & paths):
            matches[str(row["pr"])] = {"head": row["head"], "paths": hits}
        if second in paths:
            independent[str(row["pr"])] = row["head"]
with gzip.open(root / "unresolved.jsonl.gz", "rt") as source:
    gaps = [json.loads(line) for line in source]
out = {
    "scope": "All authors' open batch PRs in the terminal inventory, compared by exact changed paths.",
    "listed": report["listed"], "verified": report["verified"],
    "reported_inventory": report["reported_inventory"], "unresolved": gaps,
    "revision_checksum": hashlib.sha256((root / "verified-versions.jsonl.gz").read_bytes()).hexdigest(),
    "target_exclusions": sorted(targets), "w116_collisions": matches,
    "also_observed_second_distance": independent,
    "complete": report["reported_inventory"] == "terminal" and not gaps and report["verified"] == report["listed"],
    "submission_route": "Published W116 opt-in on math-work main pins generation 4, W69. This job has read permissions."
}
(root / "w50-release-audit.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps(out, sort_keys=True))
