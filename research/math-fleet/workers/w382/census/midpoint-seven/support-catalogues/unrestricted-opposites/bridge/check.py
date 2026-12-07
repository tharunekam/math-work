"""Join the physical 45-site catalogue and decision-tree predicates using ordinary Lean."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

here = Path(__file__).resolve().parent
worker = here.parents[4]
build, prior, compiler = (Path(s).resolve() for s in sys.argv[1:4])
build.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(worker / "census"))
from native_project import configure

stock, version, _ = configure(build, prior, compiler)
folders = [
    here, here.parent, here.parents[1]/"lean",
    worker/"census"/"midpoint-eight", worker/"census"/"sharp-fibres",
    worker/"census"/"balanced21"/"border-kernel", worker/"census"/"sparse-midpoint",
    worker/"census"/"opposed20"/"capacity", worker/"census"/"opposed20", worker/"census",
    worker/"lean", worker/"boundary", worker/"census"/"witnesses",
]
checked = {}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def compile_module(name):
    if name == "Std" or name in checked:
        return
    dest = build / (name + ".lean")
    if name in stock.BASE:
        _, content = stock.pinned_input(name, prior)
    else:
        files = [folder / dest.name for folder in folders if (folder / dest.name).is_file()]
        if not files:
            raise FileNotFoundError(name)
        content = files[0].read_bytes()
        assert all(f.read_bytes() == content for f in files), name
    dest.write_bytes(content)
    for parent in stock.imports(dest):
        compile_module(parent)
    stock.kernel(build, name)
    checked[name] = {"source_sha256":digest(dest), "object_sha256":digest(build/(name+".olean")),
                     "command":(build/(name+".command")).read_text().strip(),
                     "stdout_sha256":digest(build/(name+".log")), "exit_status":0}

compile_module("SixSourceTable")
prefix = "Erdos142Interval90.SixSiteBridge."
names = {"SixSourceSemantics":["count_range","excluded_of_alternatives","contains_source","dense_front_contains"],
         "SixSourceTable":["source_excluded"]}
public = [(module,prefix+decl) for module, decls in names.items() for decl in decls]
axioms = stock.audit(build,"AuditSixSourceBridge", public)
result = {"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
          "compiler":version,"modules":checked,"axioms":axioms,"exit_status":0}
(build/"bridge-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
print("W382_SIX_SOURCE_BRIDGE "+json.dumps({"axioms":axioms,"modules":len(checked)},sort_keys=True))
