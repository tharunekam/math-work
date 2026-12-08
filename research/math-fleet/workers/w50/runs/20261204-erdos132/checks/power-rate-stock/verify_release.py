"""Rebuild the pinned power bound and both transfers to the catalogue using stock Lean."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

packet = Path(__file__).resolve().parent
project, work, receipt = [Path(x).resolve() for x in sys.argv[1:4]]
work.mkdir(parents=True, exist_ok=True)
receipt.mkdir(parents=True, exist_ok=True)
manifest = json.loads((packet / "source-pins.json").read_text(encoding="utf-8"))
pins = manifest["pins"]
env = dict(os.environ)
roots = [work, project / ".lake/build/lib/lean"]
roots.extend(sorted((project / ".lake/packages").glob("*/.lake/build/lib/lean")))
env["LEAN_PATH"] = os.pathsep.join(map(str, roots))

def command(args, directory=work):
    return subprocess.check_output(args, cwd=directory, env=env).decode("utf-8").strip()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def source_hash(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

version = command(["lean", "--version"])
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert (project / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
assert command(["git", "rev-parse", "HEAD"], project) == pins["formal-conjectures"]
assert command(["git", "rev-parse", "HEAD"], project / ".lake/packages/mathlib") == pins["mathlib"]
print(version, flush=True)
groups = [
    ("factory", "https://github.com/lefttosolve2/open-math-agents.git",
     ["OMAStatements/S_erdos_132.lean", "OMAReductions/R_erdos_132_R1.lean", "factory.lean"]),
    ("rate", "https://github.com/jeanfelixM/open-math-agents.git",
     ["ThresholdPolynomial.lean", "RateInversion.lean", "PowerRate.lean", "replay.ps1", "verification.md"])
]
for group, remote, names in groups:
    cache = work / (group + ".git")
    subprocess.run(["git", "init", "--bare", "--quiet", str(cache)], check=True)
    hashes = [manifest["files"][n]["blob"] for n in names]
    subprocess.run(["git", "fetch", "--quiet", "--no-tags", remote, *hashes], cwd=cache, check=True)
    for name, blob in zip(names, hashes):
        data = subprocess.check_output(["git", "cat-file", "blob", blob], cwd=cache)
        target = work / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
evidence_repo = Path(command(["git", "rev-parse", "--show-toplevel"], packet)).resolve()
for name in ["FactoryAsymptotic.lean", "PowerAsymptotic.lean"]:
    path = (packet / name).relative_to(evidence_repo).as_posix()
    blob = command(["git", "rev-parse", "HEAD:" + path], evidence_repo)
    assert blob == manifest["files"][name]["blob"], (name, blob)
    data = subprocess.check_output(["git", "cat-file", "blob", blob], cwd=evidence_repo)
    (work / name).write_bytes(data)

for name, expected in manifest["files"].items():
    data = (work / name).read_bytes()
    assert source_hash(data) == expected["blob"] and digest(data) == expected["sha256"], name
def code_tokens(text):
    """Strip nested Lean comments and string literals before checking research source."""
    parts = []
    i = depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            else:
                string = text[i] != '"'
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = end if end >= 0 else len(text)
            parts.append(" ")
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            parts.append(" ")
        elif text[i] == '"':
            string = True
            i += 1
            parts.append(" ")
        else:
            parts.append(text[i])
            i += 1
    assert not depth and not string
    return "".join(parts)

targets = {
    "PowerRate": {"RareDistanceRate.explicit_plane", "RareDistanceRate.cardinality_bound",
                  "RareDistanceRate.power_rate_247400"},
    "FactoryAsymptotic": {"Erdos132.TwoBridge.level_target_curves", "Erdos132.outsideTwo",
                          "Erdos132W50.asymptotic_of_factory"},
    "PowerAsymptotic": {"RareDistanceRate.power_rate_247400", "Erdos132W50.asymptotic_of_power_rate"}
}
approved = {"propext", "Classical.choice", "Quot.sound"}
modules = ["OMAStatements/S_erdos_132", "OMAReductions/R_erdos_132_R1", "factory",
           "FactoryAsymptotic", "ThresholdPolynomial", "RateInversion", "PowerRate", "PowerAsymptotic"]
statuses = {}
for name in modules:
    src = work / (name + ".lean")
    obj = work / (name + ".olean")
    forbidden = re.findall(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafeCast|ofReduceBool|trustCompiler)\b",
                           code_tokens(src.read_text(encoding="utf-8")))
    assert forbidden == (["sorry"] if name == "OMAStatements/S_erdos_132" else []), (name, forbidden)
    cmd = ["lean", "-j1", "-s", "65536", "-o", name + ".olean", name + ".lean"]
    print("+", *cmd, flush=True)
    proc = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = receipt / (name.replace("/", ".") + ".log")
    log.write_bytes(proc.stdout)
    output = proc.stdout.decode("utf-8", errors="replace").replace("\r\n","\n")
    print(output, flush=True)
    print("EXIT", proc.returncode, name, flush=True)
    assert proc.returncode == 0, (name, proc.returncode)
    if name != "OMAStatements/S_erdos_132":
        assert "declaration uses 'sorry'" not in output and "declaration uses `sorry`" not in output and "sorryAx" not in output
    rows = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output, re.M)
    if name in targets:
        assert {n for n, _ in rows} == targets[name] and len(rows) == len(targets[name]), name
    for n, axes in rows:
        assert {a.strip() for a in axes.split(",") if a.strip()} <= approved, (n, axes)
    statuses[name] = {"command":cmd, "exit_status":proc.returncode, "source_sha256":digest(src.read_bytes()),
                      "olean_sha256":digest(obj.read_bytes()), "stdout_sha256":digest(proc.stdout),
                      "axioms":dict(rows)}
    (receipt / "modules.json").write_text(json.dumps(statuses, indent=2) + "\n", encoding="utf-8")
shutil.copyfile(packet / "source-pins.json",receipt / "source-pins.json")
(receipt/"result.json").write_text(json.dumps({"compiler":version,"commit":os.environ.get("GITHUB_SHA"),
    "proofs":list(targets["PowerAsymptotic"]),"modules":len(statuses),"exit_status":0},indent=2)+"\n",encoding="utf-8")
print("VERIFIED the polynomial lower bound and both canonical asymptotic proofs", flush=True)
