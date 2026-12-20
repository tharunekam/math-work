"""Check the complete unordered six-line theorem in the checked indexed environment with stock Lean."""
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
ap.add_argument("baseline", type=Path)
ap.add_argument("--commit", required=True)
args = ap.parse_args()
assert re.fullmatch("[0-9a-f]{40}", args.commit)
out = args.out.resolve()
assert out.joinpath("E19IndexedRank6Coverage.olean").is_file()
assert out.joinpath("E19CensusFirst5.olean").is_file()
search = "." + os.pathsep + str(args.baseline.resolve())
lean = str(args.kernel.resolve())
version = subprocess.check_output([lean, "--version"], text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
(out / "version.txt").write_text(version)
(out / "commit.txt").write_text(args.commit + "\n")
expected = {
    "E19IndexedPrefix": ["extend"],
    "E19CensusBound": ["minimum_three", "profile", "length_le_eleven", "complete"],
    "E19CensusOrder": ["Geometry.perm", "ordered_legal", "arrange", "of_legal", "cover"],
    "E19CensusFirst6": ["covers"],
    "E19UnorderedSix": ["covers"],
}
report = []
for module, names in expected.items():
    source_dir = args.source if module in {"E19CensusBound", "E19CensusOrder"} else args.source / "indexed-adapters"
    shutil.copyfile(source_dir / (module + ".lean"), out / (module + ".lean"))
    command = [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
               "-o", module + ".olean", module + ".lean"]
    (out / (module + ".command")).write_text("LEAN_PATH=" + shlex.quote(search) + " " + shlex.join(command) + "\n")
    with (out / (module + ".stdout")).open("wb") as stdout, (out / (module + ".stderr")).open("wb") as stderr:
        p = subprocess.run(command, cwd=out, env={**os.environ, "LEAN_PATH": search}, stdout=stdout, stderr=stderr)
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
        full = module + "." + name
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
(out / "unordered-rank-six-kernel.json").write_text(json.dumps(report, indent=2) + "\n")
