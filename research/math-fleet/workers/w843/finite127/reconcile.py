"""Reconcile the exact cutoff-127 proof with every canonical Erdős 687 reduction."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

CANONICAL = "61e934b0741523526a9391dd513c9c6f645735f1"
VERIFIED = "18ff28c76b5b2203a9c8ded8dd47f50c7466ffa1"
FAMILY = "Erdos687.erdos_687"
def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args])

def write(name, data):
    Path("results", name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

def main():
    root = Path("evidence/research/math-fleet/workers/w843")
    assert git("canonical", "rev-parse", "HEAD").decode().strip() == CANONICAL
    assert git("evidence", "rev-parse", "HEAD").decode().strip() == VERIFIED
    report = json.loads((root / "finite127/receipts/47622105427.json").read_bytes())
    raw = (root / "finite127/receipts/47622105427.log").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == report["raw_log_sha256"]
    assert report["module_count"] == len(report["modules"]) == 1513
    assert len({m["module"] for m in report["modules"]}) == 1513
    assert all(m["exit"] == 0 for m in report["modules"])
    assert len(report["axioms"]) == 26
    assert all(set(m["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for m in report["axioms"])
    assert {m["declaration"] for m in report["axioms"]} >= {"Fleet687.Exact127.exact_on_interval"}
    dirs = ("reductions", "proofs", "statements")
    entries = {}
    for directory in dirs:
        for line in git("canonical", "ls-tree", "HEAD:" + directory).decode().splitlines():
            metadata, file = line.split("\t", 1)
            if file.startswith(FAMILY) and file.endswith(".lean"):
                entries[directory + "/" + file] = metadata.split()[-1]
    declarations = {}
    start = re.compile(r"(?m)^(?:noncomputable\s+)?(?:def|abbrev)\s+(H[1-9][0-9]*)\s*:\s*Prop\s*:=")
    next_item = re.compile(r"(?m)^(?:/--|(?:noncomputable\s+)?(?:def|abbrev|theorem|lemma|namespace|end)\b)")
    for path, blob in entries.items():
        if not path.startswith("reductions/"):
            continue
        source = git("canonical", "show", "HEAD:" + path).decode()
        matches = list(start.finditer(source))
        if not matches:
            raise ValueError("reduction has no registered hypothesis: " + path)
        for match in matches:
            end = next_item.search(source, match.end())
            body = source[match.end():end.start() if end else len(source)].strip()
            step = Path(path).stem + "." + match[1]
            if step in declarations:
                raise ValueError("duplicate declaration: " + step)
            declarations[step] = {"reduction": path, "reduction_blob": blob, "statement": body,
                "proof_blob": entries.get("proofs/" + step + ".lean"),
                "cutoff_literal": bool(re.search(r"\b127\b", body)),
                "value_literal": bool(re.search(r"\b(?:353|354)\b", body))}
    family = {k: v for k, v in declarations.items() if k.startswith(FAMILY + ".parts.iii.")}
    summary = {"canonical": CANONICAL, "verified_worker": VERIFIED, "original_run": 47622105427,
        "original_job": 145995280505, "all_family_file_count": len(entries),
        "all_family_reductions": sum(p.startswith("reductions/") for p in entries),
        "all_family_hypotheses": len(declarations), "part_iii_hypotheses": len(family),
        "part_iii_open_proof_paths": sum(d["proof_blob"] is None for d in family.values()),
        "literal_candidates": sorted(k for k,v in declarations.items() if v["cutoff_literal"] or v["value_literal"]),
        "verified_statement": "127 ≤ x ≤ 130 implies Erdos687.Y x = 353"}
    if len(family) < 40:
        raise ValueError("prior canonical family coverage disappeared")
    write("canonical-statements.json", {"files":entries,"declarations":declarations})
    write("summary.json", summary)
    print(json.dumps(summary), flush=True)

if __name__ == "__main__":
    main()
