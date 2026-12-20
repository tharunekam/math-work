"""Check the standalone arithmetic for census prefixes and marked triples with stock Lean."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import shlex
import shutil
import subprocess

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("kernel", type=Path)
ap.add_argument("source", type=Path)
ap.add_argument("out", type=Path)
ap.add_argument("--commit", required=True)
args = ap.parse_args()
assert re.fullmatch("[0-9a-f]{40}", args.commit)
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)
lean = str(args.kernel.resolve())
version = subprocess.check_output([lean, "--version"], text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
(out / "version.txt").write_text(version)
(out / "commit.txt").write_text(args.commit + "\n")
expected = {
    "E19Packed": ["sixSeven_checked"],
    "E19FastPacked": ["quick_sound"],
    "E19PaletteDecision": ["assigned_mem","five_sound","accepted_cases","certified","cover_page"],
    "E19IndexedCensus": ["Bank.address_mem","valid_of_address","checked_of_addresses","leaf_entry","branch_entries","extend_family"],
    "E19SurvivorRouter": ["cutLeaf","keepLeaf","routeBranch","applyLayer"],
    "E19PaletteJoin": ["page_models","append"],
    "E19PaletteTransport": ["missing_of_equivalent","coloring_of_equivalent","equivalent_of_perm","classify","classify_from_catalog"],
    "E19CensusBound": ["minimum_three","profile","length_le_eleven","complete"],
    "E19SurvivorPruning": ["weaken","extend_assignment","one_new_color","subtree","safe_capacity","cost_floor","room_of_loss","subtree_of_loss"],
    "E19SurvivorSafety": ["minimum_extension","extension_length","cut_is_safe","safe_cons","advance","classify"],
    "E19CensusOrder": ["Geometry.perm","ordered_legal","arrange","of_legal","cover"],
    "E19PalettePigeonhole": ["separate","short_classified","only_six_through_eleven"],
    "E19PrunedH3Assembly": ["transport","all_geometry"],
    "E19PrunedTail": ["visit","route_only","classify_one","classify_two","exact_ten","exact_eleven"],
    "E19DirectPaletteEvidence": ["good_thirteen","covered","classify_page"],
    "E19TailDecision": ["sound","complete_sound"],
    "E19ProceduralCensus": ["kept","child_equivalent","advance","original"],
    "E19ProceduralOrder": [],
    "E19ProceduralPaint": [],
    "E19ProceduralTrials": ["original","first_counts","three_settled","three"],
}
report = []
for module, names in expected.items():
    folders = {"E19SurvivorRouter":"survivor-indexed","E19SurvivorSafety":"survivor-indexed","E19PrunedH3Assembly":"survivor-indexed",
               "E19PrunedTail":"survivor-indexed","E19DirectPaletteEvidence":"survivor-indexed","E19TailDecision":"survivor-indexed",
               "E19PaletteTransport":"survivor-indexed","E19SurvivorPruning":"survivor-pruning"}
    if module.startswith("E19Procedural"):
        folders[module]="survivor-indexed"
    src = args.source / folders.get(module,"") / (module + ".lean")
    shutil.copyfile(src, out / (module + ".lean"))
    command = [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
               "-o", module + ".olean", module + ".lean"]
    (out / (module + ".command")).write_text("LEAN_PATH=. " + shlex.join(command) + "\n")
    with (out / (module + ".stdout")).open("wb") as stdout, (out / (module + ".stderr")).open("wb") as stderr:
        p = subprocess.run(command, cwd=out, env={**os.environ, "LEAN_PATH": "."}, stdout=stdout, stderr=stderr)
    (out / (module + ".exit")).write_text(str(p.returncode) + "\n")
    messages = (out / (module + ".stdout")).read_text()
    errors = (out / (module + ".stderr")).read_text()
    if p.returncode or errors:
        raise RuntimeError((module, p.returncode, messages[-4000:], errors[-2000:]))
    records = [json.loads(line) for line in messages.splitlines()]
    assert len(records) == len(names), (module, records)
    axioms = {}
    for name, row in zip(names, records, strict=True):
        text = row["data"]
        full = ("E19Packed.Fast" if module == "E19FastPacked" else module) + "." + name
        assert row["severity"] == "information" and "'" + full + "'" in text, text
        match = re.search(r"depends on axioms: \[([^\]]+)\]", text)
        if "does not depend on any axioms" in text:
            bound = []
        else:
            assert match and set(match[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, text
            bound = match[1].split(", ")
        axioms[full] = bound
        print(text, flush=True)
    report.append({"module": module, "axioms": axioms, "exit": p.returncode,
                   "sourceSha256": sha256((out / (module + ".lean")).read_bytes()).hexdigest(),
                   "oleanSha256": sha256((out / (module + ".olean")).read_bytes()).hexdigest()})
(out / "kernel.json").write_text(json.dumps(report, indent=2) + "\n")
