"""Compile and audit every module of the explicit degree-ten Jacobsthal proof."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

worker, result = map(Path, sys.argv[1:])
root = worker / "research/tenth-power"
out = result / "tenth-power"
src, objects, logs = (out/name for name in ("sources", "objects", "logs"))
for directory in (src, objects, logs):
    directory.mkdir(parents=True, exist_ok=True)
pin = json.loads((root / "full-contract.json").read_bytes())
allowed = {"propext", "Classical.choice", "Quot.sound"}
env = dict(os.environ)
env["LEAN_PATH"] = str(objects) + os.pathsep + env["LEAN_PATH"]


def save(name, value):
    (out / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n",
                             encoding="utf-8", newline="\n")


def git_id(data):
    return sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def audit(data, expected):
    remaining = list(expected)
    found = {}
    for line in data.decode("utf-8").splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line.strip())
        closed = re.fullmatch(r"'([^']+)' does not depend on any axioms", line.strip())
        if not (match or closed):
            raise ValueError("unexpected Lean output: "+line[:240])
        name = (match or closed).group(1)
        axes = [] if closed else [v.strip() for v in match.group(2).split(",")]
        matches = [v for v in remaining if name == v or name.endswith("."+v)]
        if len(matches) != 1 or name in found or set(axes) - allowed:
            raise ValueError("unexpected declaration or axiom set: "+name)
        remaining.remove(matches[0])
        found[name] = axes
    if remaining:
        raise ValueError("missing axiom output: "+repr(remaining))
    return found


rows = pin["modules"]
names = list(rows)
checked = {}
for index, (name, row) in enumerate(rows.items()):
    data = (worker / row["source"]).read_bytes()
    if git_id(data) != row["git_blob"] or ("sha256" in row and sha256(data).hexdigest() != row["sha256"]):
        raise ValueError("source identity mismatch: "+name)
    code = data.decode("utf-8")
    declared = re.findall(r"(?m)^\s*#print\s+axioms\s+(\S+)\s*$", code)
    if len(declared) != row["expected_reports"] or len(set(declared)) != len(declared):
        raise ValueError("unexpected axiom directives: "+name)
    if row.get("exports") and declared != row["exports"]:
        raise ValueError("incorrect analytic export set: "+name)
    imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.]+)\s*$", code)
    deps = [module for module in imports if module in rows]
    if not set(deps) <= set(names[:index]):
        raise ValueError("dependency order: "+name)
    if re.search(r"(?m)^\s*(?:sorry|admit|axiom)\b", code):
        raise ValueError("admission: "+name)
    (src / (name+".lean")).write_bytes(data)
    checked[name] = (data, declared, deps)

assert rows["BlockTenth"]["exports"][-1] == "Fleet687.Bonferroni.Y_polynomial_10"
receipts = {}
for name, (data, declared, deps) in checked.items():
    missing = [d for d in deps if receipts[d]["status"] != "accepted"]
    if missing:
        receipts[name]={"status":"uncompiled-dependency", "blocked_by": missing}
        save("commands.json", receipts)
        continue
    source = src / (name + ".lean")
    obj = objects / (name + ".olean")
    command = [shutil.which("lean"), "-DwarningAsError=true", "--root="+str(src), "-o", str(obj), str(source)]
    started = time.monotonic()
    proc = subprocess.run(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = proc.stdout
    (logs / (name+".log")).write_bytes(output)
    entry = {"status":"failed","exit":proc.returncode,"command":command,
             "seconds":round(time.monotonic()-started,3),"source_sha256":sha256(data).hexdigest(),
             "source_git_blob":git_id(data),"log_sha256":sha256(output).hexdigest()}
    if proc.returncode == 0 and obj.is_file() and obj.stat().st_size:
        try:
            entry["axioms"] = audit(output,declared)
            entry["olean_sha256"] = sha256(obj.read_bytes()).hexdigest()
            entry["status"] = "accepted"
        except ValueError as err:
            entry["audit_error"] = str(err)
    receipts[name] = entry
    print("W843_TENTH_KERNEL",name,json.dumps(entry,sort_keys=True),flush=True)
    if entry["status"] != "accepted":
        print(output.decode("utf-8","replace")[:10000],flush=True)
    save("commands.json",receipts)
complete = all(r["status"] == "accepted" for r in receipts.values())
report = {"complete":complete, "source_commit":os.environ.get("GITHUB_SHA"), "kernel":pin["kernel"],
          "modules":len(receipts), "expected_exports":sum(r["expected_reports"] for r in rows.values()),
          "accepted_modules":sum(r["status"]=="accepted" for r in receipts.values()),
          "accepted_exports":sum(len(r.get("axioms",{})) for r in receipts.values()),
          "target":pin["target"],"target_accepted":receipts["BlockTenth"]["status"]=="accepted",
          "exit":0 if complete else 1}
save("complete.json",report)
print("W843_TENTH_COMPLETE",json.dumps(report,sort_keys=True),flush=True)
raise SystemExit(report["exit"])
