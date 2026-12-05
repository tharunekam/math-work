import json
import re
from pathlib import Path

root = Path("result")
expected = {"WheelThirty." + w for w in ("sieve_length_le", "mem_candidates",
    "only_two", "opposite_of_bound", "profile_sum", "finite_thirty_equality",
    "exact_pair_spacing", "first_multiple_excluded")}
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = {}
for raw in (root/"lean.jsonl").read_text().splitlines():
    if not raw.strip():
        continue
    event = json.loads(raw)
    assert event.get("severity") not in {"warning", "error"}, event
    msg = event.get("data", "")
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", msg.strip())
    assert match and match[1] in expected and match[1] not in seen, event
    deps = {a.strip() for a in (match[2] or "").split(",") if a.strip()}
    assert deps <= allowed, deps
    seen[match[1]] = sorted(deps)
assert set(seen) == expected, (seen.keys(), expected)
(root/"axioms.json").write_text(json.dumps(seen, sort_keys=True, indent=2) + "\n")
