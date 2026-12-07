"""Compile and audit every module of the adaptive endpoint Jacobsthal proof."""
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
family = os.environ.get("W843_BRUN_FAMILY", "fractional-brun")
source_directories = {"fractional-brun": "eleven-thirds", "twenty-nine-eighths": "twenty-nine-eighths", "rosser-five-halves": "rosser-five-halves", "rosser-band-model": "rosser-band-model", "prime-count-quadratic": "prime-count-quadratic", "rosser-rational": "rosser-band-model/logarithmic"}
root = worker / "research" / source_directories[family]
out = result / family
src, objects, logs = (out/name for name in ("sources", "objects", "logs"))
for directory in (src, objects, logs):
    directory.mkdir(parents=True, exist_ok=True)
pin = json.loads((root / "contract.json").read_bytes())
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


all_rows = pin["modules"]
needed = set()
def visit(name):
    if name in needed:
        return
    row = all_rows[name]
    raw = (worker / row["source"]).read_bytes()
    if git_id(raw) != row["git_blob"] or sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError("pinned transitive source mismatch: "+name)
    needed.add(name)
    for dep in re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.]+)\s*$", raw.decode("utf-8")):
        if dep in all_rows:
            visit(dep)
for root_module in pin.get("roots", ["FractionalComposition", "RowPopulation"]):
    visit(root_module)
rows = {name:row for name,row in all_rows.items() if name in needed}
names = list(rows)
save("closure.json", {"required":names,"source_sha256":{n:r["sha256"] for n,r in rows.items()}})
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

target_module = pin.get("target_module", "FractionalComposition")
secondary_module = pin.get("secondary_module", "FractionalComposition")
assert pin["target"] in rows[target_module]["exports"]
assert pin["secondary_target"] in rows[secondary_module]["exports"]
def retrieve_archive(run, family, source, fixed=None):
    """Check the original hosted ZIP and its recorded canonical environment."""
    from io import BytesIO
    from zipfile import ZipFile
    repo=os.environ["GITHUB_REPOSITORY"]
    def api(route):
        return subprocess.check_output(["gh","api","repos/"+repo+"/"+route],timeout=90)
    if fixed is None:
        rows=json.loads(api(f"actions/runs/{run}/artifacts?per_page=50"))["artifacts"]
        expected={"w843-full-"+family+"-"+source, "w843-"+family+"-"+source}
        expected.update(item["name"] for item in pin.get("additional_originals", [])
                        if item["run"] == run and item["family"] == family and item["source"] == source)
        rows=[v for v in rows if v["name"] in expected]
        if not rows: return None
        if len(rows)!=1: raise ValueError("ambiguous original hosted artifact")
        item=rows[0]
        aid,size,digest=item["id"],item["size_in_bytes"],item["digest"].split(":")[1]
    else:
        aid,size,digest=fixed
    pinned=pin.get("original_artifacts", {}).get(str(run))
    if pinned and (aid,size,digest)!=(pinned["id"],pinned["size"],pinned["sha256"]):
        raise ValueError("source-pinned original archive id, byte count or digest differs")
    item=json.loads(api(f"actions/artifacts/{aid}"))
    if (item["workflow_run"]["id"]!=run or item["digest"]!="sha256:"+digest
            or item["size_in_bytes"]!=size):
        raise ValueError("original hosted artifact identity changed")
    raw=api(f"actions/artifacts/{aid}/zip")
    if len(raw)!=size or sha256(raw).hexdigest()!=digest: raise ValueError("original ZIP digest differs")
    z=ZipFile(BytesIO(raw))
    if z.testzip() is not None: raise ValueError("original ZIP CRC failed")
    (out/f"original-{aid}.zip").write_bytes(raw)
    rt=json.loads(z.read("runtime.json"))
    expected_head=source
    if (rt["source_commit"]!=expected_head or rt["formal_commit"]!=pin["canonical"]
            or rt["mathlib_commit"]!=pin["mathlib"] or rt["kernel"]!=pin["kernel"]):
        raise ValueError("original kernel environment differs")
    canonical=Path.cwd()/".lake/build/lib/lean/FormalConjectures/ErdosProblems/687.olean"
    if rt["canonical_olean_sha256"]!=sha256(canonical.read_bytes()).hexdigest():
        raise ValueError("canonical problem object differs")
    return {"archive":z,"id":aid,"sha256":digest,"run":run,"legacy":bool(fixed),"family":family}


def get_original(name,data,deps,declared,receipts,original):
    z=original["archive"]
    try:
        if original["legacy"]:
            prefix="proofs/"
            record=json.loads(z.read(prefix+name+".json"))
            body=z.read(prefix+"sources/"+name+".lean")
            obj=z.read(prefix+name+".olean")
            output=z.read(prefix+name+".log")
            expect=record["theorems"]
            source_hash=record["sha256"]
            obj_name=lambda n:prefix+n+".olean"
        else:
            prefix=original["family"]+"/"
            record=json.loads(z.read(prefix+"commands.json"))[name]
            body=z.read(prefix+"sources/"+name+".lean")
            obj=z.read(prefix+"objects/"+name+".olean")
            output=z.read(prefix+"logs/"+name+".log")
            if record["status"]!="accepted" or record["log_sha256"]!=sha256(output).hexdigest():
                return None
            expect=record["axioms"]
            source_hash=record["source_sha256"]
            obj_name=lambda n:prefix+"objects/"+n+".olean"
        if record["exit"]!=0 or data!=body or not obj or sha256(obj).hexdigest()!=record["olean_sha256"]:
            return None
        if source_hash!=sha256(data).hexdigest(): return None
        for dep in deps:
            if sha256(z.read(obj_name(dep))).hexdigest()!=receipts[dep]["olean_sha256"]:
                return None
        actual=audit(output,declared)
        if {k:set(v) for k,v in actual.items()}!={k:set(v) for k,v in expect.items()}: return None
        (objects/(name+".olean")).write_bytes(obj)
        (logs/(name+".log")).write_bytes(output)
        return {"status":"accepted","exit":0,"source_sha256":source_hash,"source_git_blob":git_id(data),
            "olean_sha256":record["olean_sha256"],"log_sha256":sha256(output).hexdigest(),"axioms":actual,
            "command":record["command"],"original_hosted_run":original["run"],
            "original_archive_id":original["id"],"original_archive_sha256":original["sha256"]}
    except KeyError:
        return None


originals=[]
fractional_predecessor = ([(pin["prior_fractional_run"], "fractional-brun",
                           pin["prior_fractional_source"], None)] if "prior_fractional_run" in pin else [])
additional_originals = [(item["run"],item["family"],item["source"],None)
                        for item in pin.get("additional_originals", [])]
for run,source_family,source,meta in additional_originals + fractional_predecessor + [
    (47820894695,"fifth-power","f9e6af8de51189ac1e5babb7e01b7aa2cf823fc2",None),
    (47814181886,"sixth-power",pin["sixth_source"],None),
    (47811112007,"terminal-blocks",pin["seventh_source"],None),
    (47803347101,"ninth-power",pin["ninth_source"],None),
    (47800931517,"tenth-power",pin["tenth_source"],None),
    (47752557703,"original", "9402398def1ed461c802567c60e782af4b6dffc4",
      (16038823167,2399180,"5cbe70ca09c8fe3bdc7b57deadece7c761e28324e79cacc7ae01c44f178d0aa2"))]:
    if "original_runs_to_reuse" in pin and run not in pin["original_runs_to_reuse"]:
        continue
    try:
        original=retrieve_archive(run,source_family,source,meta)
        if original is not None: originals.append(original)
    except (OSError,ValueError,KeyError,subprocess.SubprocessError) as error:
        print("W843_ORIGINAL_UNAVAILABLE",run,repr(error),flush=True)

receipts = {}
for name, (data, declared, deps) in checked.items():
    missing = [d for d in deps if receipts[d]["status"] != "accepted"]
    if missing:
        receipts[name]={"status":"uncompiled-dependency", "blocked_by": missing}
        save("commands.json", receipts)
        continue
    original_record = None
    for original in originals:
        original_record = get_original(name,data,deps,declared,receipts,original)
        if original_record is not None: break
    if original_record is not None:
        receipts[name]=original_record
        print("W843_ORIGINAL_OBJECT_REPLAY",name,original_record["olean_sha256"],flush=True)
        save("commands.json",receipts)
        continue
    source = src / (name + ".lean")
    obj = objects / (name + ".olean")
    command = [shutil.which("lean"), "-j1", "-DwarningAsError=true", "--root="+str(src), "-o", str(obj), str(source)]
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
    print("W843_FRACTIONAL_KERNEL",name,json.dumps(entry,sort_keys=True),flush=True)
    if entry["status"] != "accepted":
        print(output.decode("utf-8","replace")[:10000],flush=True)
    save("commands.json",receipts)
complete = all(r["status"] == "accepted" for r in receipts.values())
report = {"complete":complete, "source_commit":os.environ.get("GITHUB_SHA"), "kernel":pin["kernel"],
          "modules":len(receipts), "expected_exports":sum(r["expected_reports"] for r in rows.values()),
          "accepted_modules":sum(r["status"]=="accepted" for r in receipts.values()),
          "accepted_exports":sum(len(r.get("axioms",{})) for r in receipts.values()),
          "verified_reused_objects":sum("original_hosted_run" in r for r in receipts.values()),
          "target":pin["target"],"target_accepted":receipts[target_module]["status"]=="accepted",
          "secondary_target":pin["secondary_target"],"secondary_accepted":receipts[secondary_module]["status"]=="accepted",
          "exit":0 if complete else 1}
save("complete.json",report)
print("W843_FRACTIONAL_COMPLETE",json.dumps(report,sort_keys=True),flush=True)
raise SystemExit(report["exit"])
