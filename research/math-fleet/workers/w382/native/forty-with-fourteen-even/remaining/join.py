"""Restore all checked prefix modules, compile the quantitative theorem and characterize equality."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
FIRST = HERE.parent/"seed7576119"
sys.path.insert(0,str(FIRST))
from project import VERSION, prepare

def digest(data):
    return sha256(data).hexdigest()

def api(path):
    return subprocess.check_output(["gh","api","repos/tharunekam/math-work/actions/"+path])

def first_archive(partials):
    workflow = "w382-even14-seed7576119.yml"
    runs = json.loads(api(f"workflows/{workflow}/runs?branch=research%2Fmath-fleet%2Fw382&status=completed&per_page=100"))
    for run in runs["workflow_runs"]:
        if run["conclusion"] not in ("success","failure") or run["head_branch"] != "research/math-fleet/w382" or run["path"] != ".github/workflows/"+workflow:
            continue
        name = "even14-seed7576119-"+run["head_sha"]
        metadata = json.loads(api(f'runs/{run["id"]}/artifacts?per_page=100'))["artifacts"]
        for archive in metadata:
            if archive["name"] != name or archive["expired"]:
                continue
            meta = json.loads(api(f'artifacts/{archive["id"]}'))
            assert meta["workflow_run"]["head_sha"] == run["head_sha"] and meta["workflow_run"]["id"] == run["id"]
            data = api(f'artifacts/{archive["id"]}/zip')
            assert len(data) == meta["size_in_bytes"] and "sha256:"+digest(data) == meta["digest"]
            with ZipFile(BytesIO(data)) as z:
                assert len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None
                if "receipt/verified.json" not in z.namelist():
                    continue
                rec = json.loads(z.read("receipt/verified.json"))
                assert rec["exit_status"] == 0 and rec["compiler"] == VERSION
                assert "Erdos142Interval90.WholeMask.Seed7576119.upper39" in rec["axioms"]
                assert "Erdos142Interval90.WholeMask.Seed7576119.attained39" in rec["axioms"]
                if rec["plan_sha256"] != digest((FIRST/"seed7576119.json").read_bytes()):
                    continue
                assert rec["run"] == str(run["id"]) and rec["source"] == run["head_sha"]
                folder = partials/name
                (folder/"receipt").mkdir(parents=True)
                (folder/"receipt/verified.json").write_bytes(z.read("receipt/verified.json"))
                (folder/"build").mkdir()
                for member in z.namelist():
                    if re.fullmatch(r"build/Seed7576119\w*\.(lean|olean)",member):
                        (folder/member).write_bytes(z.read(member))
            return folder, {"id":meta["id"],"run":run["id"],"digest":meta["digest"]}
    raise RuntimeError("No completed W382 archive verifies the original complete 7576119 certificate")

worker,prior,exe,build,output,partials = [Path(a).resolve() for a in sys.argv[1:]]
stock,meta,original_hash,records = prepare(worker,prior,exe,build,output)
shutil.copyfile(HERE/"FourteenExceptions.lean",build/"FourteenExceptions.lean")
stock.kernel(build,"FourteenExceptions")
first,first_meta = first_archive(partials)
keys = [6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799]
parts = []
for key in keys:
    original = key == 7576119
    folder = first if original else partials / f'even14-part-{key}-{os.environ["GITHUB_SHA"]}'
    receipt = json.loads((folder/"receipt/verified.json").read_bytes())
    plan = (FIRST if original else folder/"receipt")/f"seed{key}.json"
    assert receipt["exit_status"] == 0 and receipt["prefix"] == key and receipt["compiler"] == VERSION
    assert receipt["original_archive"] == meta["id"] and receipt["original_archive_sha256"] == original_hash
    assert receipt["plan_sha256"] == digest(plan.read_bytes()) and receipt["axioms"]
    if not original:
        assert receipt["source"] == os.environ["GITHUB_SHA"] and receipt["run"] == os.environ["GITHUB_RUN_ID"]
    modules = {}
    for command in receipt["commands"]:
        if "object_sha256" not in command:
            continue
        source = command["command"][-1]
        assert re.fullmatch(r"[A-Za-z0-9_]+\.lean",source)
        name = source[:-5]
        assert name not in modules and command["exit_status"] == 0
        modules[name] = command
    restored = set()
    for name,command in modules.items():
        if re.fullmatch(f"Seed{key}(Cuts|Bound|Page[0-9]+)?",name):
            restored.add(name)
            for ext,field in (("lean","source_sha256"),("olean","object_sha256")):
                file = name+"."+ext
                raw = (folder/"build"/file).read_bytes()
                assert digest(raw) == command[field] and not (build/file).exists()
                (build/file).write_bytes(raw)
        elif name in ("InitialEven14","WholeMask","FourteenExceptions"):
            assert digest((build/(name+".lean")).read_bytes()) == command["source_sha256"]
    assert {f"Seed{key}",f"Seed{key}Cuts",f"Seed{key}Bound"} <= restored
    assert len(restored) == receipt["kernel_pages"]+3
    parts.append({"prefix":key,"modules":len(restored),"plan_sha256":receipt["plan_sha256"],
                  "source":receipt["source"],"run":receipt["run"],
                  "entry_object_sha256":modules[f"Seed{key}"]["object_sha256"]})
shutil.copyfile(HERE/"FourteenComplete.lean",build/"FourteenComplete.lean")
stock.kernel(build,"FourteenComplete")
exports = [("FourteenComplete","Erdos142Interval90.FourteenPrefixes."+n)
           for n in ("upper40","equality_iff","attained","exact_prefixes")]
audit = stock.audit(build,"AuditFourteenComplete",exports)
result = {"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":VERSION,
          "original_archive":meta["id"],"original_archive_sha256":original_hash,"original_first":first_meta,
          "parts":parts,"commands":records,"axioms":audit,"exit_status":0}
(output/"verified.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print(json.dumps({"prefixes":len(parts),"axioms":audit,"exit_status":0}))
