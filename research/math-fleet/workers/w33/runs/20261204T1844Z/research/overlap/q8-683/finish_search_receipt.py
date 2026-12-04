#!/usr/bin/env python3
"""Collect completed bounded-search evidence without changing its claims."""
import hashlib
import json
from pathlib import Path
import platform
import re
import subprocess

from check_candidate import verify

HERE = Path(__file__).parent
log = (HERE / "cover-search.log").read_text()
ends = [line for line in log.splitlines() if line.startswith("END ")]
best = verify(HERE / "best-infeasible.json")
if not best["c4_free"]:
    assert ends, "Cover search has not completed; do not issue a completion receipt."
summary = {}
if ends:
    summary = dict(re.findall(r"([A-Za-z_]+)=([^ ]+)", ends[-1]))
    assert int(summary["best_uncovered"]) == best["square_cycles"]
seed = verify(HERE / "reference-q8-682.json")
raw = (HERE / "reference-q8-682.json").read_bytes()
blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
assert blob == "c25ed4e330d02571c90e8a188d1fc0b6b86d39e0"
receipt = {
    "status": "FOUND_CANDIDATE_REQUIRING_REVIEW" if best["c4_free"] else "BOUNDED_SEARCH_COMPLETED_NO_VALID_WITNESS",
    "python": platform.python_version(),
    "compiler": subprocess.check_output(["g++", "--version"], text=True).splitlines()[0],
    "reference_repository": "minamominamoto/c4free-hypercube",
    "reference_commit": "b94577fd5e06e62e1c6895b7e4d2b0abeaea411b",
    "reference_git_blob_verified": blob,
    "commands": [
        "g++ -O3 -std=c++17 -Wall -Wextra w33-research/overlap/q8-683/search_cover.cpp -o w33-research/overlap/q8-683/search_cover",
        "w33-research/overlap/q8-683/search_cover w33-research/overlap/q8-683/seed-bits.txt w33-research/overlap/q8-683/best-infeasible.json 900 860820261204 > w33-research/overlap/q8-683/cover-search.log 2>&1",
        "python -u w33-research/overlap/q8-683/search_neighborhood_milp.py > w33-research/overlap/q8-683/milp-search.log 2>&1",
        "python -u w33-research/overlap/q8-683/search_neighborhood_milp.py --facet-bounds > w33-research/overlap/q8-683/facet-milp-search.log 2>&1",
        "python w33-research/overlap/q8-683/check_candidate.py w33-research/overlap/q8-683/best-infeasible.json --allow-infeasible",
        "python w33-research/overlap/q8-683/verify_seed_neighborhood.py > w33-research/overlap/q8-683/seed-neighborhood-verification-receipt.json",
        "python w33-research/overlap/q8-683/verify_seed_pair_neighborhood.py > w33-research/overlap/q8-683/seed-pair-neighborhood-verification-receipt.json"
    ],
    "command_working_directory": "/workspace/scratch/0e5953ea306e",
    "cover_search_summary": summary,
    "reference_verification": seed,
    "best_infeasible_candidate_verification": best,
    "generic_milp": json.loads((HERE / "milp-search-receipt.json").read_text()),
    "facet_milp": json.loads((HERE / "facet-milp-search-receipt.json").read_text()),
    "exact_neighborhood_fact": "The verified coloring and disjoint-clause certificates exclude every 683-edge augmentation with at most five seed deletions; any such graph differs from this seed in at least thirteen edges.",
    "scope": "No 683-edge square-free witness was found unless c4_free is explicitly true above. An infeasible incumbent is not a graph witness. Timeouts do not establish nonexistence. The exact local-neighborhood computation is not a global upper bound and is not Lean verified. Erdos86.erdos_86 remains open."
}
(HERE / "best-infeasible-verification-receipt.json").write_text(json.dumps(best, indent=2) + "\n")
(HERE / "completed-search-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
included = [
    "SEARCH_PLAN.md", "deconfliction-audit.json", "deconfliction-followup.json", "reference-q8-682.json", "reference-provenance.json",
    "reference-verification-receipt.json", "seed-bits.txt", "search_cover.cpp", "search_neighborhood_milp.py",
    "check_candidate.py", "verify_seed_neighborhood.py", "seed-neighborhood-verification-receipt.json",
    "verify_seed_pair_neighborhood.py", "seed-pair-coloring-certificate.json",
    "seed-pair-neighborhood-verification-receipt.json", "SEED_NEIGHBORHOOD_OBSTRUCTION.md",
    "cover-search.log", "milp-search.log", "milp-search-receipt.json", "facet-milp-search.log",
    "facet-milp-search-receipt.json", "best-infeasible.json", "best-infeasible-verification-receipt.json",
    "completed-search-receipt.json", "finish_search_receipt.py"
]
manifest = {"files": [{"path": f, "bytes": (HERE / f).stat().st_size,
                         "sha256": hashlib.sha256((HERE / f).read_bytes()).hexdigest()} for f in included],
            "excluded": ["compiled search_cover executable", "preflight-infeasible.json", "Python cache"],
            "scope": "Hashes of the completed supporting experiment; does not replace the worker's authoritative research index."}
(HERE / "PACKET_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"status": receipt["status"], "cover": summary,
                  "best_square_cycles": best["square_cycles"], "packet_files": len(included)}, indent=2))
