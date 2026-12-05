"""Compare compiler reports against each source's requested axiom audit."""
from pathlib import Path
import json
import re
import sys

sources, results = map(Path, sys.argv[1:])
approved = {"propext", "Classical.choice", "Quot.sound"}
summary = {}
for source in sorted(sources.glob("*.lean")):
    name = source.stem
    wanted = re.findall(r"^#print axioms\s+([\w.]+)", source.read_text(), re.M)
    diagnostics = [json.loads(line) for line in (results / f"{name}.jsonl").read_text().splitlines() if line.strip()]
    assert (results / f"{name}.exit").read_text().strip() == "0", name
    assert not (results / f"{name}.stderr").read_text().strip(), name
    assert not any(d["severity"] in {"warning", "error"} for d in diagnostics), name
    reports = {}
    for d in diagnostics:
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", d["data"].strip(), re.S)
        independent = re.fullmatch(r"'([^']+)' does not depend on any axioms", d["data"].strip())
        if match:
            axioms = {a.strip() for a in match[2].split(",") if a.strip()}
            assert axioms <= approved, (name, axioms)
            reports[match[1]] = sorted(axioms)
        elif independent:
            reports[independent[1]] = []
    assert len(wanted) == len(reports), (name, wanted, reports)
    for theorem in wanted:
        assert sum(n == theorem or n.endswith("." + theorem) for n in reports) == 1, (name, theorem)
    summary[name] = reports
(results / "axiom-audit.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
