"""Replay the population theorem with exact original kernel-object dependencies."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

study, checkout, archive_dir, output = [Path(p).resolve() for p in sys.argv[1:]]
output.mkdir(parents=True, exist_ok=True)
pins = json.loads((study / "replay-pins.json").read_bytes())
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert pins["compiler"] in version and "4.33.1" in version
sha = lambda data: hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
def commit_source(path, expected_blob, expected_digest):
    relative = path.relative_to(checkout).as_posix()
    data = subprocess.check_output(["git","cat-file","blob","HEAD:"+relative], cwd=checkout)
    assert blob(data)==expected_blob and sha(data)==expected_digest
    return data

objects = {}
source_digests = {}
donor_receipts = []
for donor in pins["donors"]:
    path = archive_dir / (donor["name"]+".zip")
    data = path.read_bytes()
    assert len(data)==donor["bytes"] and sha(data)==donor["sha256"]
    with zipfile.ZipFile(path) as archive:
        members = archive.namelist()
        assert len(members)==len(set(members)) and archive.testzip() is None
        checker = json.loads(archive.read("receipt.json"))
        assert checker["passed"] and checker["source_commit"]==donor["checkout"]
        assert int(checker["run"])==donor["run"] and checker["release_sha256"]==pins["release"]
        for module, result in checker["files"].items():
            assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",module)
            assert result["passed"] and result["exit"]==0 and not result["diagnostics"]
            assert set(result["exports"])==set(result["axioms"])
            assert all(set(axes)<={"propext","Classical.choice","Quot.sound"} for axes in result["axioms"].values())
            source = archive.read(module+".source.lean")
            if module in source_digests:
                assert source_digests[module] == sha(source)
            source_digests[module] = sha(source)
            object_name = "compiled/"+module+".olean"
            assert sha(source)==result["source_sha256"] and sha(archive.read(object_name))==result["olean_sha256"]
            for name in members:
                if not name.startswith("compiled/"+module+".") or name.endswith(".lean"):
                    continue
                leaf = name.removeprefix("compiled/")
                assert "/" not in leaf and "\\" not in leaf
                content = archive.read(name)
                digest = sha(content)
                if leaf in objects:
                    assert objects[leaf]==digest
                else:
                    (output / leaf).write_bytes(content)
                    objects[leaf]=digest
        donor_receipts.append({"id":donor["id"],"sha256":sha(data),"source":checker["source_commit"],
                               "modules":len(checker["files"]),"members":len(members)})
seven = pins["base_seven_history"]
sources = {
    "W51SevenHistory":commit_source(checkout/seven["path"],seven["blob"],seven["sha256"]),
    "W51ForcedPhysicalPopulation":commit_source(study/"W51ForcedPhysicalPopulation.lean",
                                               pins["source_git_blob"],pins["source_sha256"])
}
study_triple = pins["triple_escape"]
for dependency, binding in pins["triple_dependencies"].items():
    original = commit_source(checkout/binding["path"], binding["git"], binding["sha256"])
    if dependency != "W51SevenHistory":
        assert source_digests[dependency] == sha(original), dependency
sources["W51TripleEscape"] = commit_source(checkout/study_triple["path"], study_triple["git"], study_triple["sha256"])
records = []
for module, data in sources.items():
    assert not re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b", data)
    source = output / (module+".lean")
    source.write_bytes(data)
    required = re.findall(r"^#print axioms ([\w.]+)", data.decode(), re.M)
    cmd = ["lean","-j1","--json","-o",module+".olean",source.name]
    obj = output/(module+".olean")
    if obj.exists():
        obj.unlink()
    run = subprocess.run(cmd, cwd=output, env={**os.environ,"LEAN_PATH":str(output)}, capture_output=True)
    (output/(module+".stdout")).write_bytes(run.stdout)
    (output/(module+".stderr")).write_bytes(run.stderr)
    messages = [json.loads(line) for line in run.stdout.splitlines()]
    diagnostics = [row for row in messages if row.get("severity") in ("warning","error")]
    axes = {}
    for row in messages:
        text = row.get("data","")
        none = re.fullmatch(r"'([^']+)' does not depend on any axioms",text,re.S)
        deps = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
        if none: axes[none[1]]=[]
        if deps: axes[deps[1]]=[s.strip() for s in deps[2].split(",")]
    obj = output/(module+".olean")
    passed = (run.returncode==0 and not run.stderr and not diagnostics and obj.is_file() and obj.stat().st_size>0
              and bool(required) and len(required)==len(axes)
              and all(any(k==r or k.endswith("."+r) for k in axes) for r in required)
              and all(set(values)<={"propext","Classical.choice","Quot.sound"} for values in axes.values()))
    if module=="W51ForcedPhysicalPopulation":
        passed = passed and axes==pins["expected_axioms"]
    if module == "W51TripleEscape":
        passed = passed and set(axes) == set(study_triple["exports"])
    records.append({"module":module,"source_sha256":sha(data),"command":cmd,"exit":run.returncode,
                    "diagnostics":diagnostics,"axioms":axes,"stderr_sha256":sha(run.stderr),
                    "stdout_sha256":sha(run.stdout),"olean_sha256":sha(obj.read_bytes()) if obj.exists() else None,
                    "olean_bytes":obj.stat().st_size if obj.exists() else 0,"passed":bool(passed)})
    print("W51_ORIGINAL_RECORD",json.dumps(records[-1],sort_keys=True),flush=True)
    print("W51_ORIGINAL_STDOUT",module,run.stdout.hex(),flush=True)
    print("W51_ORIGINAL_STDERR",module,run.stderr.hex(),flush=True)
    result={"commit":subprocess.check_output(["git","rev-parse","HEAD"],cwd=checkout,text=True).strip(),
            "version":version,"dependency_archives":donor_receipts,"records":records}
    (output/"clean-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
    if module == "W51SevenHistory" and not passed:
        raise SystemExit(1)
raise SystemExit(0 if all(item["passed"] for item in records) else 1)
