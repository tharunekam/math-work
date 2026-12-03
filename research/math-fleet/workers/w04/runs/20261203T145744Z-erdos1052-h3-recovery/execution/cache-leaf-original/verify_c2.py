"""Bind six already staged canonical sources to the C2 Git tree without invoking Lean."""
from pathlib import Path
import hashlib
import json
import subprocess

root=Path(__file__).resolve().parent.parent
c2=root/"local-candidate-v2"
checkout=c2/"checkout"
fc=root.parent/"lean-runtime/formal-conjectures"
one=json.loads((root/"inputs.json").read_bytes())
raw=(c2/"inputs.json").read_bytes()
two=json.loads(raw)
assert one["files"]==two["files"] and len(two["files"])==109
assert two["head_sha"]=="c70e934a2b4605746b8c467079ff16b3a13d48e2"
def git(*args):
    return subprocess.check_output(["git","--no-lazy-fetch","--no-optional-locks","-C",str(checkout),*args])
assert git("rev-parse","HEAD").decode().strip()==two["head_sha"]
sources={}
for f in two["files"]:
    path=f["path"]
    if not path.startswith("reductions/"):continue
    b=git("cat-file","blob",two["head_sha"]+":"+path)
    module="OMAReductions/R_"+Path(path).stem.replace(".","_")+".lean"
    assert b==(checkout/path).read_bytes()==(fc/module).read_bytes()
    assert hashlib.sha256(b).hexdigest()==f["sha256"]
    sources[path]={"git_blob":f["git_blob"],"sha256":f["sha256"],"module":module}
assert len(sources)==6
print(json.dumps({"c2_head":two["head_sha"],"c2_tree":two["tree_sha"],"c2_parents":two["parents"],"all_109_inputs_identical_to_previous":True,"c2_manifest_sha256":hashlib.sha256(raw).hexdigest(),"verified_staged_source_paths":sources},indent=2))
