"""Measure each registered theorem's source closure from original proof terms."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json
import re

area = Path(__file__).resolve().parent
analysis = area / "object-analysis"
receipt = json.loads((analysis / "receipt.json").read_bytes())
assert receipt["exit"] == 0 and len(receipt["modules"]) == 50
assert sha256((analysis / "stdout").read_bytes()).hexdigest() == receipt["stdout_sha256"]
rows = json.loads((analysis / "declarations.json").read_bytes())
identities = json.loads((area / "source-identities.json").read_bytes())
source_lines = {}
for module, item in identities["modules"].items():
    raw = (area / "sources" / item["path"]).read_bytes()
    assert sha256(raw).hexdigest() == item["sha256"] and len(raw) == item["bytes"]
    source_lines[module] = raw.decode().splitlines(keepends=True)
all_rows = defaultdict(list)
for row in rows:
    relative = Path(row["file"]).relative_to(analysis / "objects")
    row["module"] = relative.as_posix().removesuffix(".olean").replace("/", ".")
    assert row["module"] in source_lines
    all_rows[row["name"]].append(row)
by_name = {name: next((row for row in versions if row["span"]), versions[0])
           for name, versions in all_rows.items()}


def find_span(name):
    row = by_name[name]
    if row["span"]:
        return row["module"], row["span"], name
    # Generated proof helpers may be private even when their source theorem is public.
    public_name = re.sub(r"^_private\." + re.escape(row["module"]) + r"\.\d+\.", "", name)
    for candidate in [name, public_name]:
        while "." in candidate:
            candidate = candidate.rsplit(".", 1)[0]
            if candidate in by_name and by_name[candidate]["span"]:
                parent = by_name[candidate]
                return parent["module"], parent["span"], candidate
    return None


duplicates = {name: [{"module": row["module"], "kind": row["kind"], "span": row["span"]}
                     for row in versions]
              for name, versions in all_rows.items() if len(versions) > 1}
summaries = []
for root in ["Fleet687.ClassicalGap.registered_gap", "Fleet687.ClassicalGap.registered_mass"]:
    pending = [root]
    visited = set()
    while pending:
        name = pending.pop()
        if name in visited or name not in by_name:
            continue
        if by_name[name]["module"].startswith("OMAReductions."):
            continue
        visited.add(name)
        # Two generated equation names appear in multiple modules. Include every
        # original proof dependency conservatively instead of choosing one body.
        for row in all_rows[name]:
            pending.extend(row["dependencies"])
    included_lines = defaultdict(set)
    resolved = {}
    missing = []
    generated_external = []
    for name in sorted(visited):
        span = find_span(name)
        if span is None:
            if name == "ContDiffBump.mk.congr_simp":
                row = by_name[name]
                assert row["kind"] == "theorem" and row["hasValue"]
                assert "ContDiffBump.mk" in row["dependencies"]
                assert all(dep not in by_name for dep in row["dependencies"])
                generated_external.append({"name": name, "original_module": row["module"],
                    "reason": "Lean.Meta.CongrTheorems generates the congr_simp theorem for the imported Mathlib constructor"})
                continue
            missing.append(name)
            continue
        module, position, owner = span
        assert 1 <= position[0] <= position[2] <= len(source_lines[module])
        included_lines[module].update(range(position[0] - 1, position[2]))
        resolved[name] = {"module": module, "span": position, "source_owner": owner}
    sizes = {module: sum(len(source_lines[module][line].encode()) for line in lines)
             for module, lines in included_lines.items()}
    axioms = [name for name in visited if by_name[name]["kind"] == "axiom"]
    if missing or axioms:
        print(json.dumps({"root": root, "missing": missing, "axioms": axioms}, ensure_ascii=False))
    assert not missing and not axioms
    result = {"root": root, "visited": len(visited),
              "raw_declaration_line_bytes": sum(sizes.values()), "missing_ranges": missing,
              "local_axioms": axioms, "modules": sizes, "kept_names": sorted(visited),
              "resolved_spans": resolved, "duplicate_names": duplicates,
              "generated_external_congruence": generated_external,
              "scope": "Original declaration-line union, before contexts and imports; no proof shortening claim"}
    (analysis / ("closure-" + root.rsplit("_", 1)[1] + ".json")).write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    summaries.append({key: result[key] for key in [
        "root", "visited", "raw_declaration_line_bytes", "missing_ranges", "local_axioms", "modules"]})
(analysis / "summary.json").write_text(json.dumps(summaries, indent=2) + "\n")
print(json.dumps([{key: item[key] for key in [
    "root", "visited", "raw_declaration_line_bytes", "missing_ranges", "local_axioms"]}
    for item in summaries]))
