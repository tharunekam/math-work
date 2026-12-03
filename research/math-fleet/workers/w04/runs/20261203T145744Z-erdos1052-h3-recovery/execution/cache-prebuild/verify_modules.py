"""Read canonical staged sources and Lake outputs. This tool never invokes the compiler."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import sys

root=Path(__file__).resolve().parent.parent
work=root.parent
rt=work/"lean-runtime"
fc=rt/"formal-conjectures"
c=root/"checkout"
manifest=root/"inputs.json"
digest=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
assert digest(manifest)=="9b05a7b59ad88be3d4bf5977c19669ec7ad4becd8c9a91c4f72fd4c794a6fc30"
actual=json.loads(manifest.read_bytes())
def git(folder,*args):
    return subprocess.check_output(["git","--no-lazy-fetch","--no-optional-locks","-C",str(folder),*args])
assert git(c,"rev-parse","HEAD").decode().strip()==actual["head_sha"]
r=json.loads((root/"runtime.json").read_bytes())
assert git(fc,"rev-parse","HEAD").decode().strip()==r["catalog_upstream_commit"]
assert digest(rt/"lean-4.33.1-linux/bin/lean")==r["compiler_binary_sha256"]
assert digest(fc/"lake-manifest.json")==r["lake_manifest_sha256"]
for package,revision in r["dependency_commits"].items():
    assert git(fc/".lake/packages"/package,"rev-parse","HEAD").decode().strip()==revision
config=(fc/"lakefile.toml").read_text()
assert 'name = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }' in config
expected={x["path"]:x for x in actual["files"]}
scope=json.loads((root/"preflight.json").read_bytes())["resolved_dependencies"]
build=fc/".lake/build/lib/lean"
modules={}
def inspect(mod,source,sh):
    lean=fc/(mod+".lean")
    assert digest(lean)==sh
    o=build/(mod+".olean")
    t=build/(mod+".trace")
    if o.exists() or t.exists():
        assert o.is_file() and t.is_file() and o.stat().st_size>0 and json.loads(t.read_bytes())["synthetic"] is False
    return {"module":mod,"source_git_path":source,"source_sha256":sh,"source_bytes":lean.stat().st_size,
            "olean_sha256":digest(o) if o.exists() else None,"trace_sha256":digest(t) if t.exists() else None,
            "olean_bytes":o.stat().st_size if o.exists() else None,"trace_synthetic":False if t.exists() else None}
for name,dep in reversed(list(scope.items())):
    assert git(c,"cat-file","blob",actual["head_sha"]+":"+name)==(c/name).read_bytes()
    module=dep["module"].replace(".","/")
    modules[module]=inspect(module,name,expected[name]["sha256"])
external=r["external_root_module"];mp=external["path"]
old=inspect(mp,mp+".lean",external["source_sha256"])
receipt={"at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"candidate_head":actual["head_sha"],
         "stock_import_guard":"H3 candidate remains reserved for the actual stock checker.",
         "lakefile_sha256":digest(fc/"lakefile.toml"),"source_manifest_sha256":digest(manifest),
         "pinned_FC":r["catalog_upstream_commit"],"lean_binary_sha256":r["compiler_binary_sha256"],
         "external_root_module":old,"registered_modules":modules,"completed_count":sum(bool(m["trace_sha256"]) for m in modules.values())}
if len(sys.argv)>1:
    prior=json.loads(Path(sys.argv[1]).read_bytes())
    for key in ("lakefile_sha256","source_manifest_sha256","pinned_FC","lean_binary_sha256","external_root_module"):
        assert prior[key]==receipt[key]
    for key,prior_mod in prior["registered_modules"].items():
        if prior_mod["olean_sha256"]:assert prior_mod==modules[key]
print(json.dumps(receipt,indent=2))
