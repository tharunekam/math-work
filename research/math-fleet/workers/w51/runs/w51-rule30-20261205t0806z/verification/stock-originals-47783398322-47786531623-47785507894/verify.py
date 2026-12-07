"""Validate three original stock Linux ZIPs and record original worker verdicts."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import zipfile

manifest, directory = map(Path, sys.argv[1:])
directory.mkdir(exist_ok=True, parents=True)
spec = json.loads(manifest.read_bytes())
def digest(data):
    return hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n", encoding="utf-8")
for run, pin in spec.items():
    report = directory / run
    report.mkdir(exist_ok=True)
    route = "repos/tharunekam/math-work/actions/artifacts/"+str(pin["archive"])+"/zip"
    zip_path = directory / (run+".zip")
    with zip_path.open("wb") as f:
        subprocess.run(["gh","api",route],stdout=f,check=True)
    raw = zip_path.read_bytes()
    assert len(raw)==pin["size"] and digest(raw)==pin["zip_sha256"], run
    with zipfile.ZipFile(zip_path) as z:
        names = z.namelist()
        assert len(names)==len(set(names)) and z.testzip() is None
        assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts for n in names)
        result = json.loads(z.read("checker.json"))
        version = z.read("version.txt").decode().strip()
        assert result["source"]==pin["source"] and result["sponsor"]==pin["sponsor"]
        assert result["lean"]==version and pin["compiler"] in version and "4.35.0" in version
        assert result["release"]==pin["release"]
        all_modules, accepted, failed, blocked = [], [], [], []
        for rec in result["records"]:
            mod = rec["module"]
            data = z.read(mod+".lean")
            if "skipped_for_failed_prerequisite" in rec:
                assert rec["passed"] is False and rec["skipped_for_failed_prerequisite"]
                assert rec["source_blob"]==blob(data) and rec["source_sha256"]==digest(data)
                assert mod+".stdout" not in names and mod+".stderr" not in names and mod+".olean" not in names
                assert mod in pin["worker"] and pin["worker"][mod]["blob"]==blob(data)
                assert set(rec["skipped_for_failed_prerequisite"]) <= set(failed+blocked)
                blocked.append(mod)
                all_modules.append(mod)
                continue
            out, err = z.read(mod+".stdout"), z.read(mod+".stderr")
            assert rec["source_blob"]==blob(data) and rec["source_sha256"]==digest(data)
            assert rec["stdout_sha256"]==digest(out) and rec["stderr_sha256"]==digest(err)
            assert rec["command"]==["lean","-j1","--json","-o",mod+".olean",mod+".lean"]
            if mod+".olean" in names:
                obj=z.read(mod+".olean")
                assert len(obj)==rec["olean_bytes"] and digest(obj)==rec["olean_sha256"]
            else:
                assert rec["olean_bytes"]==0 and rec["olean_sha256"] is None
            all_modules.append(mod)
            if mod not in pin["worker"]:
                assert mod.startswith("Ruliology/")
                continue
            original=pin["worker"][mod]
            assert blob(data)==original["blob"] and digest(data)==original["sha256"]
            declaration={}
            events=[json.loads(x) for x in out.splitlines() if x.strip()]
            for e in events:
                text=e.get("data","")
                free=re.fullmatch(r"'([^']+)' does not depend on any axioms",text)
                deps=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
                if free: declaration[free[1]]=[]
                if deps: declaration[deps[1]]=[k.strip() for k in deps[2].split(",")]
            assert declaration==rec["axioms"]
            bad=[e for e in events if e.get("severity") in ("warning","error")]
            assert bad==rec["diagnostics"]
            if rec["passed"]:
                assert not bad and not err and rec["exit"]==0 and rec["olean_bytes"]>0
                assert len(declaration)==len(original["exports"])>0
                assert all(any(n==k or n.endswith("."+k) for n in declaration) for k in original["exports"])
                assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in declaration.values())
                accepted.append(mod)
            else:
                assert rec["exit"]!=0 or bad or err
                failed.append(mod)
            record=dict(original=rec,original_version=version,source=pin["source"],run=pin["run"],job=pin["job"],
                        artifact=pin["archive"],zip_sha256=digest(raw),zip_git_blob=blob(raw),
                        stdout_b64=base64.b64encode(out).decode(),stderr_b64=base64.b64encode(err).decode())
            save(report/(mod+".json"),record)
            print("W51_ARCHIVE_WORKER "+json.dumps(record,sort_keys=True),flush=True)
        assert sorted(accepted)==sorted(pin["expected_passed"]) and sorted(failed)==sorted(pin["expected_failed"])
        members={n:digest(z.read(n)) for n in names}
        summary=dict(run=pin["run"],job=pin["job"],source=pin["source"],artifact=pin["archive"],
                     zip_sha256=digest(raw),zip_git_blob=blob(raw),zip_bytes=len(raw),members=len(names),
                     accepted=accepted,failed=failed,blocked=blocked,modules=all_modules,original_checker_sha256=digest(z.read("checker.json")))
        save(report/"members.json",members)
        save(report/"summary.json",summary)
        (report/"checker.json").write_bytes(z.read("checker.json"))
        print("W51_ARCHIVE_SUMMARY "+json.dumps(summary,sort_keys=True),flush=True)
