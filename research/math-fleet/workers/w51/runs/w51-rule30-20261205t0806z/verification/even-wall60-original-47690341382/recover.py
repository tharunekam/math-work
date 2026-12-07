"""Verify and reuse the original Windows kernel objects, then compile the repaired joins."""
from pathlib import Path
from io import BytesIO
import hashlib
import json
import os
import re
import subprocess
import sys
import zipfile

sys.stdout.reconfigure(encoding="utf-8")
here = Path(__file__).resolve().parent
spec = json.loads((here / "pins.json").read_bytes())
old = spec["original"]
mode = sys.argv[1]
base = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
out = base / "evidence" / mode
build = out / "compiled"
build.mkdir(parents=True, exist_ok=True)
environment = {**os.environ, "LEAN_PATH": str(build)}
accepted_axioms = {"propext", "Classical.choice", "Quot.sound"}
units = spec["units"]
restored = {}
records = {}
archives = {}

def save():
    result = {"head": head, "run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
              "version": version, "archive_sha256": old["release"], "mode": mode,
              "original_archives": archives, "restored": restored, "new_checks": records}
    (out / "receipt.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def git(*a):
    return subprocess.check_output(["git", *a], cwd=base)

head = git("rev-parse","HEAD").decode().strip()
assert head == os.environ["GITHUB_SHA"]
version = subprocess.check_output(["lean","--version"],text=True).strip()
assert old["compiler"] in version and "4.33.1" in version and "windows" in version.lower()

def pinned(meta):
    s = git("cat-file","blob","HEAD:" + meta["path"])
    assert blob(s) == meta["git"] and sha(s) == meta["sha256"]
    return s

bank = json.loads(pinned(spec["bank"]))["modules"]
assert len(bank) == 265

def source(name, old_sound=False):
    if name in bank:
        return bank[name].encode("utf-8")
    if old_sound and name == "W51EvenWall60Bounds":
        return pinned(spec["original_bounds"])
    return pinned(units[name])

def exports(name, raw):
    n = re.findall(rb"^namespace ([\w.]+)$",raw,re.M)
    assert len(n) == 1, name
    names = [(n[0]+b"."+m).decode() for m in re.findall(rb"^#print axioms (\w+)$",raw,re.M)]
    assert names and len(names) == len(set(names))
    if name in units:
        assert names == units[name]["exports"]
    return names

def with_audit(raw, names):
    return raw+b"\n"+b"".join(("#print axioms _root_."+n+"\n").encode() for n in names)

def parse(name, raw, stdout):
    names = exports(name, raw)
    first = (raw+b"\n").count(b"\n")+1
    diagnostics, reports = [], {}
    for line in stdout.splitlines():
        msg = json.loads(line)
        if msg.get("severity") in ("warning","error"):
            diagnostics.append(msg)
        pos = msg.get("pos", {})
        index = pos.get("line",0)-first
        if msg.get("severity") != "information" or pos.get("column") != 0 or not 0 <= index < len(names):
            continue
        theorem = names[index]
        data = msg.get("data","")
        if data == "'"+theorem+"' does not depend on any axioms":
            deps = []
        else:
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data, re.S)
            assert m and m[1] == theorem, (name,theorem,data)
            deps = [w.strip() for w in m[2].split(",") if w.strip()]
        assert theorem not in reports
        reports[theorem] = deps
    return diagnostics, reports

command_base = ["lean","-j1","--json","-o"]
def prove(name):
    if name in records:
        return records[name]["passed"]
    if name in restored:
        return True
    raw = source(name)
    assert not re.search(rb"\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s",raw,re.M), name
    deps = [m.decode() for m in re.findall(rb"^import (\w+)$", raw, re.M) if m != b"Init"]
    if not all(prove(dep) for dep in deps):
        records[name] = {"passed":False, "blocked_by":[dep for dep in deps if dep in records and not records[dep]["passed"]]}
        save()
        return False
    names = exports(name,raw)
    audit = with_audit(raw,names)
    (out/(name+".source.lean")).write_bytes(raw)
    (build/(name+".lean")).write_bytes(audit)
    obj = build/(name+".olean")
    assert not obj.exists()
    cmd = command_base+[obj.name,name+".lean"]
    try:
        result = subprocess.run(cmd,cwd=build,env=environment,capture_output=True,timeout=1800)
        code,stdout,stderr = result.returncode,result.stdout,result.stderr
    except subprocess.TimeoutExpired as exc:
        code,stdout,stderr = 124,exc.stdout or b"",exc.stderr or b""
    (out/(name+".stdout")).write_bytes(stdout)
    (out/(name+".stderr")).write_bytes(stderr)
    diagnostics, axioms = parse(name,raw,stdout)
    passed = (code == 0 and not stderr and not diagnostics and set(axioms) == set(names) and
              all(set(deps) <= accepted_axioms for deps in axioms.values()) and obj.is_file() and obj.stat().st_size > 0)
    records[name] = {"source_git":blob(raw),"source_sha256":sha(raw),"command":cmd,"cwd":str(build),
                     "exit":code,"diagnostics":diagnostics,"axioms":axioms,"passed":passed,
                     "stdout_sha256":sha(stdout),"stderr_sha256":sha(stderr),
                     "olean_bytes":obj.stat().st_size if obj.is_file() else 0,
                     "olean_sha256":sha(obj.read_bytes()) if obj.is_file() else None}
    save()
    print("W51_RECHECK",name,code,passed,json.dumps(axioms,sort_keys=True),flush=True)
    if not passed:
        for diagnostic in diagnostics:
            print(name,json.dumps(diagnostic,ensure_ascii=False),flush=True)
    return passed

def api(path):
    return subprocess.check_output(["gh","api","repos/"+old["repository"]+"/"+path])

def restore(artifact, job, group):
    label = "sound" if group is None else "group-"+group
    orig = out/"original-zips"
    orig.mkdir(exist_ok=True)
    packed = api("actions/artifacts/"+str(artifact["id"])+"/zip")
    digest = sha(packed)
    assert len(packed) == artifact["size_in_bytes"] and "sha256:"+digest == artifact["digest"]
    (orig/(label+".zip")).write_bytes(packed)
    published = old["artifacts"].get(artifact["name"])
    if published:
        assert published == {"id":artifact["id"],"bytes":len(packed),"digest":"sha256:"+digest}
    with zipfile.ZipFile(BytesIO(packed)) as z:
        members = z.namelist()
        assert len(members) == len(set(members))
        directory = "sound/" if group is None else "group/"
        receipt = json.loads(z.read(directory+"receipt.json"))
        assert receipt["run"] == str(old["run"]) and receipt["source_commit"] == old["source"]
        assert receipt["release_sha256"] == old["release"] and receipt["lean"] == version
        expected = {"W51BitParallel","W51EvenWallCheck","W51SevenHistory","W51EvenWall60Calibration","W51EvenWall60Blocks"}
        if group is None:
            expected |= {"W51ForcedHalf","W51ForcedPacked","W51EvenWallSound","W51EvenWallCover","W51EvenWall60Bounds","W51EvenWall60Exact"}
            assert not receipt["passed"] and job["conclusion"] == "failure"
        else:
            start = 32*int(group)
            expected |= {"W51EvenWall60Block"+format(i,"03d") for i in range(start,start+32)}
            expected.add("W51EvenWall60Group"+group)
            assert receipt["passed"] and job["conclusion"] == "success"
        assert set(receipt["files"]) == expected
        verified = {}
        for name, item in receipt["files"].items():
            raw = source(name,old_sound=group is None)
            names = exports(name,raw)
            assert raw == z.read(directory+name+".source.lean")
            assert z.read(directory+"compiled/"+name+".lean")==with_audit(raw,names)
            assert sha(raw) == item["source_sha256"] and item["exports"] == names
            assert item["command"] == command_base+[name+".olean",name+".lean"]
            stdout = z.read(directory+name+".stdout")
            stderr = z.read(directory+name+".stderr")
            diagnostics, axioms = parse(name,raw,stdout)
            assert diagnostics == item["diagnostics"] and axioms == item["axioms"]
            if group is None and name in ("W51EvenWall60Bounds","W51EvenWall60Exact"):
                assert not item["passed"] and item["exit"] == 1
                assert any(d.get("severity")=="error" for d in diagnostics)
                if name=="W51EvenWall60Bounds":
                    assert {m["pos"]["line"] for m in diagnostics} == {54,73}
                else:
                    assert any("unknown module prefix 'W51EvenWall60Bounds'" in m["data"] for m in diagnostics)
                verified[name] = {"original_exit":1,"original_diagnostics":diagnostics,"imported":False}
                continue
            obj = z.read(directory+"compiled/"+name+".olean")
            assert item["passed"] and item["exit"] == 0 and not stderr and not diagnostics
            assert set(axioms) == set(names) and all(set(a) <= accepted_axioms for a in axioms.values())
            assert obj and sha(obj) == item["olean_sha256"]
            evidence = {"source_git":blob(raw),"source_sha256":sha(raw),"olean_sha256":sha(obj),"olean_bytes":len(obj),
                        "original_job":job["id"],"original_artifact":artifact["id"],"command":item["command"],
                        "exit":0,"axioms":axioms,"stdout_sha256":sha(stdout),"stderr_sha256":sha(stderr)}
            verified[name] = evidence
            if name not in restored:
                restored[name] = evidence
                (build/(name+".olean")).write_bytes(obj)
        archives[label] = {"id":artifact["id"],"bytes":len(packed),"sha256":digest,"job":job["id"],
                           "original_head":old["source"],"receipt_sha256":sha(z.read(directory+"receipt.json")),
                           "members":len(members),"outputs":verified}
    save()
    print("W51_RESTORED",label,artifact["id"],digest,len(verified),flush=True)

if mode == "symbols":
    passed = prove("W51TripleSwitches")
    save()
    raise SystemExit(0 if passed else 1)

assert mode=="even"
r = json.loads(api("actions/runs/"+str(old["run"])))
assert r["head_sha"] == old["source"] and r["run_attempt"] == old["attempt"] and r["path"] == old["workflow"]
jobs = json.loads(api("actions/runs/"+str(old["run"])+"/jobs?per_page=100"))["jobs"]
artifacts = json.loads(api("actions/runs/"+str(old["run"])+"/artifacts?per_page=100"))["artifacts"]
by_name = {v["name"]:v for v in artifacts}
seen = []
for job in sorted(jobs,key=lambda j:(j["name"]!="theorem",j["name"])):
    name = job["name"]
    if name not in old["job_ids"] or job["status"] != "completed":
        continue
    assert job["id"] == old["job_ids"][name] and job["run_id"] == old["run"] and job["run_attempt"] == 1 and job["head_sha"] == old["source"]
    if name=="theorem":
        group,marker = None,"sound"
    else:
        group = re.fullmatch(r"ground \((\d\d)\)",name)[1]
        marker = "group-"+group
    target = "w51-even-wall60-"+marker+"-"+old["source"]+"-1"
    assert target in by_name and not by_name[target]["expired"]
    restore(by_name[target],job,group)
    if group is not None:
        seen.append(group)
assert "sound" in archives and {"00","01","04","05","06"} <= set(seen)
fixed = prove("W51EvenWall60Exact")
if set(seen) == {format(i,"02d") for i in range(8)}:
    final = prove("W51EvenWall60Result")
    status = "full-original-table-and-sharp-classification" if final else "final-join-failed"
else:
    final = None
    status = "partial-original-certificate"
summary = {"status":status,"groups":sorted(seen),"chunks":512*len(seen),"pages":32*len(seen),
           "repaired_exact_passed":fixed,"full_sharp_theorem_passed":final,
           "canonical_singleton_claim_proved":False}
(out/"scope.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
save()
print("W51_PHYSICAL_SCOPE",json.dumps(summary),flush=True)
raise SystemExit(0 if fixed and final is not False else 1)
