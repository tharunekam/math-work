"""Fuse two successfully checked native graphs and recheck the full canonical theorem."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("formal", type=Path)
parser.add_argument("public_fork", type=Path)
parser.add_argument("first_four", type=Path)
parser.add_argument("fifth", type=Path)
parser.add_argument("results", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
formal = args.formal.resolve()
objects = formal / ".lake/build/lib/lean"
results = args.results.resolve()
results.mkdir(parents=True, exist_ok=True)
used = {}

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def restore(rows, object_dir, expected):
    if len(rows) != len(expected) or {row["module"] for row in rows} != set(expected):
        raise ValueError("Incomplete module set in " + str(object_dir))
    for row in rows:
        module = row["module"]
        source = expected[module]
        if row["exit"] != 0 or (source and row["source_sha256"] != source):
            raise ValueError("Missing positive pinned verdict for " + module)
        original = object_dir / (module + ".olean")
        sha = digest(original)
        if sha != row["olean_sha256"] or module in used:
            raise ValueError("Unmatched kernel object " + module)
        used[module] = {"source_sha256": row["source_sha256"], "olean_sha256": sha}
        shutil.copy2(original, objects)

def require_compiler(root):
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in (root/"lean-version.txt").read_text(encoding="utf-8-sig"):
        raise ValueError("Native compiler mismatch")
    if (root/"mathlib.sha").read_text().strip() != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("Mathlib mismatch")

for root in (args.first_four, args.fifth):
    require_compiler(root)
if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=formal, text=True).strip() != "9097e2f90e66d2f6244209cb1c07f7120d17ec53":
    raise ValueError("Formal Conjectures mismatch")
compiler = subprocess.check_output(["lake","env","lean","--version"],cwd=formal,text=True).strip()
if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in compiler: raise ValueError("Final compiler mismatch")

fork = args.public_fork.resolve()
if subprocess.check_output(["git","rev-parse","HEAD"],cwd=fork,text=True).strip() != "f23406421331edab8d05630a459c149eb145769e":
    raise ValueError("The canonical 20-file public staging tree changed")

def checked_wrapper(row, module):
    raw=(fork/row["target"]).read_bytes()
    sha=hashlib.sha256(raw).hexdigest()
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if sha != row["sha256"] or blob != row["blob"] or len(raw) != row["bytes"]:
        raise ValueError("Public source binding mismatch for "+row["target"])
    lines=raw.decode("utf-8").splitlines(keepends=True)
    boundary=max(i for i,l in enumerate(lines) if l.startswith("import "))+1
    body="".join(lines[boundary:])
    if body.count("theorem OMA.solution :") != 1 or "_root_." in body:
        raise ValueError("Unexpected source namespace in "+row["target"])
    wrapped="".join(lines[:boundary])+"\nnamespace "+module+"\n"+body.replace("theorem OMA.solution :","theorem result :",1)+"\nend "+module+"\n"
    return hashlib.sha256(wrapped.encode()).hexdigest()

prefix_inputs=json.loads((here/"sources.json").read_bytes())
small={row["name"]: checked_wrapper(row,row["name"]) for row in prefix_inputs}
small.update({"W844FourthArithmetic":digest(here/"FourthArithmetic.lean"),
              "W844FourthClosed":digest(here/"FourthClosed.lean"), "W844AllPrefix":digest(here/"AllPrefix.lean")})
restore(json.loads((args.first_four/"prefix/modules.json").read_bytes()),
        args.first_four/"prefix-objects", small)
fifth_dir=here.parent/"e4-closure"
large={"W844Input"+row["name"]:checked_wrapper(row,"W844Input"+row["name"]) for row in json.loads((fifth_dir/"sources.json").read_bytes())}
large.update({"W844FifthArithmetic":digest(fifth_dir/"Arithmetic.lean"),
              "W844FifthBinding":digest(fifth_dir/"Binding.lean"),"W844FifthClosed":digest(fifth_dir/"ClosedCount.lean")})
frozen=json.loads((fifth_dir/"both-windows-kernel-receipt.json").read_bytes())
windows={m["name"]:m["sha256"] for m in frozen["native"]["all_25_modules"]}
checkpoint=json.loads((fifth_dir/"resume-477025/resume-input.json").read_bytes())
resumed=args.fifth/"fifth-resume"
completion=json.loads((resumed/"completion.json").read_bytes())
reused=json.loads((resumed/"reused-modules.json").read_bytes())
new=json.loads((resumed/"new-modules.json").read_bytes())
if (completion["accepted"] is not True
    or completion["original_artifact"] != checkpoint["artifact_id"]
    or completion["original_sha256"] != checkpoint["artifact_sha256"]
    or completion["reused"] != 29 or completion["new"] != 4
    or completion["exact_count"] != {"argument":30110134441897,"prime_counting":1003670521508}
    or reused != checkpoint["accepted_modules"]
    or [row["module"] for row in new] != checkpoint["remaining"]):
    raise ValueError("The completed fifth graph does not match its original checkpoint")
restore(reused+new, args.fifth/"fifth-objects", large | windows)
fifth_log=(resumed/"W844FifthClosed.log").read_text(encoding="utf-8")
for theorem in ["W844Fifth.registered","W844Fifth.exact_count"]:
    if f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in " ".join(fifth_log.split()):
        raise ValueError("Missing resumed fifth axiom audit of "+theorem)

src=formal/"W844AllEndpoints.lean"
shutil.copy2(here/"AllEndpoints.lean", src)
out=objects/"W844AllEndpoints.olean"
command=["lake","env","lean","-j","2","-DautoImplicit=true","-DrelaxedAutoImplicit=true","-o",str(out),src.name]
with (results/"whole-kernel.log").open("wb") as stream:
    p=subprocess.run(command,cwd=formal,stdout=stream,stderr=subprocess.STDOUT)
log=(results/"whole-kernel.log").read_text(encoding="utf-8",errors="replace")
print(log,flush=True)
record={"compiler":compiler, "command":command,"exit":p.returncode,"source_sha256":digest(src),
        "inputs":used, "fifth_completion":completion, "olean_sha256":digest(out) if p.returncode==0 and out.is_file() else None}
(results/"whole-kernel.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
p.check_returncode()
for theorem in ["W844AllEndpoints.registered","W844AllEndpoints.exact_counts"]:
    if f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in " ".join(log.split()):
        raise ValueError("Missing axiom audit of " + theorem)

# Preserve the closed imports needed to consume the result in the 82-rank bridge.
archive = results / "objects"
archive.mkdir(exist_ok=True)
for module in [*used, "W844AllEndpoints"]:
    shutil.copy2(objects / (module+".olean"), archive / (module+".olean"))
reduction_root = objects/"OMAReductions"
for file in reduction_root.glob("R_OeisA247824_conjecture_2_R2*.olean"):
    target=archive/"OMAReductions"/file.name
    target.parent.mkdir(exist_ok=True)
    shutil.copy2(file,target)
inventory={p.relative_to(archive).as_posix():digest(p) for p in sorted(archive.rglob("*.olean"))}
if "W844AllEndpoints.olean" not in inventory or inventory["W844AllEndpoints.olean"] != record["olean_sha256"]:
    raise RuntimeError("The final theorem object did not round-trip")
(results/"object-sha256.json").write_text(json.dumps(inventory,indent=2)+"\n",encoding="utf-8")
