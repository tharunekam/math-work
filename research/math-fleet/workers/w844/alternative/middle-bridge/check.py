"""Validate two conditional consequences against the exact enrolled reduction modules."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone

root = Path(os.environ["GITHUB_WORKSPACE"])
formal = root / "formal"
worker = root / "work/research/math-fleet/workers/w844"
private = worker / "alternative/middle-bridge"
results = root / "results"
prefix = "OeisA247824.conjecture_2.R2"
middle = prefix + ".H4.R1.H1.R1.H4.R1"
source = "MiddleFromPrimeCount.lean"


def Git(*args, cwd=root):
    return subprocess.check_output(["git", *map(str, args)], cwd=cwd, text=True).strip()


def write(name, obj):
    (results / name).write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")


def check():
    results.mkdir(exist_ok=True)
    assert Git("rev-parse", "HEAD", cwd=formal) == os.environ["FCPIN"]
    assert Git("rev-parse", "HEAD", cwd=root / "canonical") == os.environ["BASE"]
    lib = formal / "OMAReductions"
    lib.mkdir(exist_ok=True)
    with (formal / "lakefile.toml").open("a", encoding="utf-8") as config:
        config.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    known = [
        (root / "canonical/reductions", prefix, None),
        (root / "canonical/reductions", prefix + ".H4.R1", None),
        (root / "canonical/reductions", prefix + ".H4.R1.H1.R1", "ef16c23edab3e656240a53630b59f6b570b7de88"),
        (worker / "reductions", middle, "1f55277f63deb7338ca87b396d3861d9edc8fc45"),
        (worker / "components-3/reductions", middle + ".H3.R1", "188f65983b96db3613317e80dfa6f26ff10e2e20"),
        (worker / "components/reductions", middle + ".H4.R1", "58259404c898148cc8ff9c4b7ca1b8c72705f553"),
    ]
    provenance = {}
    for directory, problem, expected in known:
        path = directory / (problem + ".lean")
        blob = Git("hash-object", path)
        if expected:
            assert blob == expected, (problem, blob, expected)
        elif directory == root / "canonical/reductions":
            assert blob == Git("rev-parse", "HEAD:reductions/" + path.name, cwd=root / "canonical")
        provenance[problem] = blob
        shutil.copyfile(path, lib / ("R_" + re.sub("[^A-Za-z0-9]", "_", problem) + ".lean"))
    shutil.copyfile(private / source, formal / source)
    sourcehash = Git("hash-object", formal / source)
    assert sourcehash == Git("rev-parse", "HEAD:research/math-fleet/workers/w844/alternative/middle-bridge/" + source, cwd=root / "work")
    write("source.json", {"git_blob": sourcehash, "sha256": hashlib.sha256((formal / source).read_bytes()).hexdigest(),
                         "base": os.environ["BASE"], "parents": provenance, "formal_conjectures": os.environ["FCPIN"],
                         "mathlib": os.environ["MATHPIN"], "source_commit": Git("rev-parse", "HEAD", cwd=root / "work")})
    modules = ["OMAReductions.R_" + re.sub("[^A-Za-z0-9]", "_", k[1]) for k in known[-2:]]
    commands = [["lake", "build", *modules], ["lake", "env", "lean", "-j1", "-M", "5200",
                 "-DwarningAsError=true", source]]
    write("commands.json", commands)
    for name, command in zip(["prerequisites", "implications"], commands):
        with (results / (name + ".stdout")).open("wb") as out, (results / (name + ".stderr")).open("wb") as err:
            result = subprocess.run(command, cwd=formal, stdout=out, stderr=err)
        (results / (name + ".exit")).write_text(str(result.returncode) + "\n")
        if result.returncode:
            print((results / (name + ".stdout")).read_text(encoding="utf-8", errors="replace")[-7000:])
            print((results / (name + ".stderr")).read_text(encoding="utf-8", errors="replace")[-7000:])
            raise SystemExit(result.returncode)
    reports = {}
    text = (results / "implications.stdout").read_text(encoding="utf-8")
    for i in (3, 4):
        theorem = "W844.MiddleFromPrimeCount.endpoint" + str(i)
        match = re.search(re.escape("'" + theorem + "'") + r" depends on axioms:\s*\[([^]]*)\]", text)
        assert match, (theorem, text)
        axioms = {a.strip() for a in match[1].split(",")}
        assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, (theorem, axioms)
        reports[theorem] = sorted(axioms)
    write("axioms.json", reports)
    print(json.dumps(reports))


def save():
    if not (results / "commands.json").exists():
        return
    selected = ["source.json", "commands.json", "prerequisites.exit", "prerequisites.stderr", "implications.stdout",
                "implications.stderr", "implications.exit", "axioms.json", "lean-version.txt", "mathlib.sha"]
    files = {s: (results / s).read_text(encoding="utf-8", errors="replace") for s in selected if (results / s).exists()}
    if files.get("prerequisites.exit", "").strip() != "0":
        files["prerequisites.stdout"] = (results / "prerequisites.stdout").read_text(encoding="utf-8", errors="replace")
    record = {"completed_at": datetime.now(timezone.utc).isoformat(), "github_run": os.environ["GITHUB_RUN_ID"],
              "attempt": os.environ["GITHUB_RUN_ATTEMPT"], "conditional_only": True, "files": files}
    data = (json.dumps(record, indent=2) + "\n").encode()
    path = "research/math-fleet/workers/w844/alternative/middle-bridge/verification/" + record["github_run"] + "-" + record["attempt"] + ".json"
    request = {"branch": "research/math-fleet/w844", "message": "A247824 H4: preserve the original conditional-implication kernel receipt [skip ci]",
               "content": base64.b64encode(data).decode()}
    remote = "repos/" + os.environ["GITHUB_REPOSITORY"] + "/contents/" + path
    for attempt in range(3):
        completed = subprocess.run(["gh", "api", "-X", "PUT", remote, "--input", "-"], input=json.dumps(request), text=True, capture_output=True)
        if not completed.returncode:
            return
        existing = subprocess.run(["gh", "api", remote + "?ref=research/math-fleet/w844"], capture_output=True, text=True)
        if not existing.returncode and base64.b64decode(json.loads(existing.stdout)["content"]) == data:
            return
    raise RuntimeError(completed.stderr)


if __name__ == "__main__":
    {"check": check, "save": save}[sys.argv[1]]()
