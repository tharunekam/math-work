"""Verify original W51 Actions artifacts against exact source and print original compiler diagnostics."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import traceback
import urllib.request
import zipfile

REPO="tharunekam/math-work"
SOURCE=Path(__file__).resolve().parent
ROOT=Path.cwd()
OUT=ROOT/"originals"
OUT.mkdir(exist_ok=True)

def api(path):
    request=urllib.request.Request("https://api.github.com/repos/"+REPO+"/"+path,headers={"User-Agent":"W51-original-replay","Accept":"application/vnd.github+json"})
    request.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
    with urllib.request.urlopen(request,timeout=180) as response:
        return response.read()

def oid(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def inspect(entry):
    run,job,artifact=(entry[k] for k in ("run","job","artifact"))
    sha=entry["source"]
    assert isinstance(run,int) and isinstance(job,int) and isinstance(artifact,int)
    assert re.fullmatch("[0-9a-f]{40}",sha)
    original=json.loads(api(f"actions/artifacts/{artifact}"))
    assert original["workflow_run"]["id"]==run and original["workflow_run"]["head_sha"]==sha
    assert original["workflow_run"]["head_branch"]=="research/math-fleet/w51"
    assert original["workflow_run"]["head_repository_id"]==1481102258
    assert original["digest"]==entry["digest"] and original["size_in_bytes"]==entry["bytes"]
    record=json.loads(api(f"actions/jobs/{job}"))
    assert record["run_id"]==run and record["head_sha"]==sha and record["status"]=="completed"
    folder=OUT/str(run)
    folder.mkdir(exist_ok=True)
    raw=api(f"actions/artifacts/{artifact}/zip")
    assert len(raw)==entry["bytes"] and "sha256:"+sha256(raw).hexdigest()==entry["digest"]
    zipped=folder/"original.zip"
    zipped.write_bytes(raw)
    review=folder/"immutable-provenance.json"
    profile=entry.get("profile","scoped")
    assert profile in {"scoped","scoped-partial","center","canonical","canonical-native-companion","interrupted-three","native-preparation","sparse-preflight","strict-complete","refined-complete"}
    report=folder/"diagnostics.json"
    if profile in {"canonical","canonical-native-companion"}:
        from canonical_replay import canonical
        audited=canonical(entry,zipped,folder)
    elif profile=="native-preparation":
        from native_preparation import inspect_preparation
        audited=inspect_preparation(entry,zipped,folder,record)
    elif profile=="interrupted-three":
        from interrupted_three import interrupted
        audited=interrupted(entry,zipped,folder,api)
    else:
        checker=SOURCE.parent/("candidate/center-coverage/audit_original.py" if profile=="center" else "candidate/gate-language/spatial-check/audit_scoped.py")
        findings={}
        with zipfile.ZipFile(zipped) as file:
            receipt_name="partial-receipt.json" if profile=="scoped-partial" else "receipt.json"
            prefix={"sparse-preflight":"preflight/","strict-complete":"complete/","refined-complete":"complete/"}.get(profile,"")
            receipt=json.loads(file.read(prefix+receipt_name))
            if profile=="scoped-partial":
                assert "receipt.json" not in file.namelist() and receipt.get("complete") is False and receipt["passed"] is False
            for name,module in receipt["files"].items():
                if module["passed"]:
                    continue
                issues=[x for x in module["diagnostics"] if x.get("severity") in {"warning","error"}]
                stderr=file.read(prefix+name+".stderr").decode()
                findings[name]={"exit":module["exit"],"diagnostics":issues,"stderr":stderr}
                for item in issues:
                    print("ORIGINAL_DIAGNOSTIC",run,name,json.dumps(item,ensure_ascii=False),flush=True)
                if stderr:
                    print("ORIGINAL_STDERR",run,name,json.dumps(stderr),flush=True)
        report=folder/"diagnostics.json"
        report.write_text(json.dumps(findings,indent=2)+"\n")
        subprocess.run([sys.executable,str(checker),str(zipped),str(ROOT),sha,entry["digest"],
                        str(run),str(job),str(artifact),str(review)]+(["--partial"] if profile=="scoped-partial" else ["--subdir","preflight/"] if profile=="sparse-preflight" else ["--subdir","complete/","--strict-forest"] if profile=="strict-complete" else ["--subdir","complete/","--refined-forest"] if profile=="refined-complete" else []),check=True)
        audited=json.loads(review.read_bytes())
        assert audited["source_commit"]==sha and audited["run"]==run and audited["job"]==job
        assert all(module["passed"]==audited["modules"][name]["passed"] for name,module in receipt["files"].items())
    if "expected_canonical_exports" in entry:
        assert audited["passed"] and record["conclusion"]=="success"
        assert sum(module["declarations"] for module in audited["modules"].values())==entry["expected_canonical_exports"]
    if "expect" in entry:
        expected=entry["expect"]
        observed={name:{"passed":m["passed"],"reports":m["declarations"],"exit":m["exit"]}
                  for name,m in audited["modules"].items()}
        assert record["conclusion"]==expected["conclusion"], (run,record["conclusion"])
        if observed!=expected["modules"]:
            changed=sorted(name for name in set(observed)|set(expected["modules"])
                if observed.get(name)!=expected["modules"].get(name))
            raise ValueError(("original ZIP differs from original job output",run,changed))
        print("ORIGINAL_JOB_EQ_ZIP",run,len(observed),flush=True)
    objects={v.name:oid(v.read_bytes()) for v in (zipped,review,report)}
    print("ORIGINAL_CHECK",json.dumps({"run":run,"job":job,"source":sha,"status":record["conclusion"],
          "passed":audited["passed"],"clean_modules":sum(m["passed"] for m in audited["modules"].values()),
          "verified_exports":sum(m["declarations"] for m in audited["modules"].values() if m["passed"]),
          "objects":objects},sort_keys=True),flush=True)
    return objects

manifest=json.loads((SOURCE/"request.json").read_text())
assert manifest and len(manifest)==len({r["run"] for r in manifest})
all_objects={}
failed=[]
for e in manifest:
    try:
        all_objects[str(e["run"])]=inspect(e)
    except Exception as exc:
        failed.append(e["run"])
        traceback.print_exc()
        print("ORIGINAL_AUDIT_FAILED",e["run"],type(exc).__name__,str(exc),flush=True)
(OUT/"objects.json").write_text(json.dumps(all_objects,indent=2)+"\n")
if failed:
    raise SystemExit(1)
