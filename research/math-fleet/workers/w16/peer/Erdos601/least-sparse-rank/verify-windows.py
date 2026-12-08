from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
root = Path(os.environ["GITHUB_WORKSPACE"])
here = Path(__file__).resolve().parent
stage, formal, results = (root / p for p in ["stage", "formal", "results"])
for directory in (stage, results):
    directory.mkdir(exist_ok=True)
manifest = json.loads((here / "sparse-dependencies.json").read_bytes())
assert manifest["commit"] == "dea36040a4538cf6fe5c565bbecf2749ec68cdc5"
canonical = "52009956837f8ded82f9617c63135d1970e70f92"
digest = lambda data: hashlib.sha256(data).hexdigest()
for name, rec in manifest["sources"].items():
    donor = name == "CanonicalEHM"
    repo = root / ("canonical" if donor else "source")
    ref = canonical if donor else manifest["commit"]
    data = subprocess.check_output(["git", "-C", str(repo), "show", ref + ":" + rec["path"]])
    assert digest(data) == rec["sha256"], (name, rec["path"])
    (stage/(name+".lean")).write_bytes(data)
for name in ("MinimalSparseGame", "CardinalSparseGame"):
    (stage/(name+".lean")).write_bytes((here/(name+".lean")).read_bytes())
lean = os.environ["NATIVE_LEAN"]
version = subprocess.check_output([lean, "--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
lp = subprocess.check_output(["lake", "env", sys.executable, "-c",
    "import os;print(os.environ['LEAN_PATH'])"],cwd=formal,text=True).strip()
env = dict(os.environ, LEAN_PATH=str(stage)+os.pathsep+lp)
standard = {"propext","Classical.choice","Quot.sound"}
audits = re.compile(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")
counts = {"SparseNaturalRank":4,"PrincipalNaturalRank":2,"CardinalSparseGame":1,"MinimalSparseGame":2}
report = {"check_commit":os.environ["GITHUB_SHA"],"source_commit":manifest["commit"],
          "canonical_commit":canonical,"lean":version,"modules":[]}
for name in ["MinimalSparseGame",*manifest["order"],"CardinalSparseGame"]:
    src, obj = (stage/(name+ext) for ext in (".lean",".olean"))
    expected = set(re.findall(r"^#print axioms ([\w.]+)\s*$",src.read_text(encoding="utf-8"),re.M))
    cmd = [lean,"-j1","-DElab.async=false"]
    if name!="CanonicalEHM":
        cmd.append("-DwarningAsError=true")
    cmd.extend(["--json","--root="+str(stage),"-o",str(obj),str(src)])
    start = time.monotonic()
    p = subprocess.run(cmd,env=env,cwd=stage,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (results/(name+".jsonl")).write_bytes(p.stdout)
    messages = [json.loads(line) for line in p.stdout.splitlines() if line.startswith(b"{")]
    seen = {}
    for message in messages:
        match = audits.fullmatch(message.get("data","")) if message.get("severity")=="information" else None
        if match:
            seen[match[1]] = sorted(x.strip() for x in (match[2] or "").split(",") if x.strip())
    ok = (p.returncode==0 and obj.is_file() and obj.stat().st_size>0 and expected<=seen.keys()
          and not any(m.get("severity")=="error" for m in messages)
          and all(set(seen[k])<=standard for k in expected))
    if name in counts:
        ok = ok and len(expected)==counts[name]
    row={"module":name,"command":cmd,"source_sha256":digest(src.read_bytes()),"exit":p.returncode,
         "stdout_sha256":digest(p.stdout),"seconds":round(time.monotonic()-start,3),"accepted":ok,
         "object_sha256":digest(obj.read_bytes()) if obj.is_file() else None,"audits":seen}
    report["modules"].append(row)
    (results/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(name, "PASS" if ok else "FAIL",row["seconds"],len(expected),flush=True)
    if not ok:
        print(p.stdout.decode(errors="replace")[-18000:],flush=True)
        raise SystemExit(1)
