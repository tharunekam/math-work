"""Exercise the checked-in publisher's read-only eligibility functions on canonical Git."""
import datetime
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import urllib.parse
import urllib.request

here=Path(__file__).resolve().parent
out=Path("publish-check")
out.mkdir(exist_ok=True)
cfg=json.loads((here/"physical-groups.json").read_bytes())
api=runpy.run_path(str(Path("registry/tools/oma_publish.py").resolve()))
root=Path("canonical").resolve()
reg=Path("registry").resolve()
revision=api["checkout_commit"](root,"HEAD")
registry=api["checkout_commit"](reg,"HEAD")
registry_rows=list(api["archived_ready"](reg,registry))
print("REAL_ARCHIVE_INTAKE",registry,len(registry_rows),flush=True)
expected=set(cfg["w27"]["files"])|set(cfg["w406"]["files"])
chosen=[row for row in registry_rows if row["path"] in expected]
assert {r["path"] for r in chosen}==expected
tracked=set(expected)
for row in chosen:
    if row.get("prerequisite_path"): tracked.add(row["prerequisite_path"])
current=api["tree"](root,revision,sorted(tracked))
available=api["check_inputs"](chosen,current)
ordered=[r["path"] for r in available]
control=json.loads(subprocess.check_output(["git","-C","control","show","HEAD:research/math-fleet/CONTROL.json"]))
held=[p for p in expected if api["target_reserved"](control["targets"].get(Path(p).stem,{}))]
data={"canonical":revision,"registry":registry,"registered_files_read_by_publisher":len(registry_rows),"control_holds":held,"selected_in_original_order":ordered,"groups":{}}
for name,group in cfg.items():
    subprocess.run(["git","-C",str(root),"fetch","--no-tags","--depth=1","--filter=blob:none","origin",group["base"]],check=True,timeout=240)
    files=group["files"]
    unchanged=api["check_batch_inputs"](root,revision,{"base":group["base"],"files":files})
    current_files=api["tree"](root,revision,sorted(files))
    data["groups"][name]={"base":group["base"],"checked_fork_head":group["head"],"exact_original_publisher_input_comparison":unchanged,"canonical_target_blobs":current_files}
    print("FORK_INPUTS",name,unchanged,len(current_files),flush=True)
print("PUBLISHER_SELECTION",len(registry_rows),len(ordered),len(held),flush=True)
paths=sorted(set.union(*(set(g["files"]) for g in cfg.values())))
paths.extend(["reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.lean","proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.H1.lean"])
for name,endpoint,extra in [("signed","queue",{}),("public_other","pending",{"by":"tharunekam"}),("public_including_owner","pending",{"by":"longvvy"})]:
    url="https://www.lefttosolve.com/api/"+endpoint+"?"+urllib.parse.urlencode({"view":"earliest","paths":",".join(paths),**extra})
    with urllib.request.urlopen(url,timeout=60) as handle: raw=handle.read()
    value=json.loads(raw)
    assert isinstance(value["earliest"],dict)
    (out/(name+".json")).write_bytes(raw)
    data[name]={"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"response":value,"sha256":hashlib.sha256(raw).hexdigest()}
    print("FIRST_PARTY",name,json.dumps(value,separators=(",",":")),flush=True)
(out/"canonical-release.json").write_text(json.dumps(data,indent=2)+"\n")
print("CANONICAL_RELEASE",json.dumps(data,separators=(",",":")),flush=True)
assert len(registry_rows) == len({row["path"] for row in registry_rows}) == 150
assert not held, held
assert set(ordered)==expected, (ordered,expected)
