"""Recheck the pinned MIT Gallai dependency closure and its Erdős 19 specialization."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path.cwd()
repo = root / "harness"
formal = root / "formal"
result = root / "result"
result.mkdir(exist_ok=True)
native = Path(os.environ["GRAPH_LEAN_BIN"])
env = dict(os.environ, PATH=str(native) + os.pathsep + os.environ["PATH"])
def run(stem, args, cwd):
    argv = list(map(str, args))
    p = subprocess.run(argv, cwd=cwd, env=env, capture_output=True)
    (result / (stem + ".command")).write_text(subprocess.list2cmdline(argv) + "\n")
    (result / (stem + ".stdout")).write_bytes(p.stdout)
    (result / (stem + ".stderr")).write_bytes(p.stderr)
    (result / (stem + ".exit")).write_text(str(p.returncode) + "\n")
    print((p.stdout + p.stderr).decode("utf-8", "replace"), flush=True)
    p.check_returncode()
    return p.stdout

head = run("worker", ["git", "rev-parse", "HEAD"], repo).decode().strip()
version = run("kernel", [native / "lean.exe", "--version"], formal).decode()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert run("formal", ["git","rev-parse","HEAD"], formal).decode().strip() == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert run("mathlib", ["git","rev-parse","HEAD"], formal/".lake/packages/mathlib").decode().strip() == "0df444a360eaa60ab8c11dca51a86af692955474"
literature = root / "gallai"
stage = root / "graph-stage"
stage.mkdir(exist_ok=True)
assert run("literature", ["git","rev-parse","HEAD"], literature).decode().strip() == "b73d8b8b4f6a402de2e387f59561c67a2f217471"
library = run("path",[native/"lake.exe","env",sys.executable,"-I","-c","import os;print(os.environ['LEAN_PATH'])"],formal).decode().strip()
env["LEAN_PATH"] = os.pathsep.join([str(stage.resolve())]+[str((formal/entry).resolve()) for entry in library.split(os.pathsep) if entry])
modules = {
  "TihanyRamsey": "34ed75c47f7bfee36fba9f80fdba3884f670a99e",
  "TihanyBookColoring": "d2cf9b0ffc7380622fdb8193cfdb282af7227611",
  "TihanyJoinSplit": "217e37f704581d9af85ec5948a86206af127a894",
  "GallaiEdmonds": "232621bae4fff703c78bcca99d7c5239d0ba41f5",
  "GallaiCritical": "d52735511ca39b1bb1a642aedd57b0feeb130398"
}
summary = {}
failed = []
for name in [*modules, "E19Gallai"]:
    file = stage / (name+".lean")
    source = (literature / file.name).read_bytes() if name in modules else (repo / "research/math-fleet/workers/w9061618/research/E19Gallai.lean").read_bytes()
    file.write_bytes(source)
    if name in modules:
        actual = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\x00" + source).hexdigest()
        assert actual == modules[name], (name, actual)
    if any((stage/(dependency+".lean")).exists() and not (stage/(dependency+".olean")).exists()
           for dependency in re.findall(r"^import ([A-Za-z0-9_]+)$", source.decode().split("/-!")[0], re.M)):
        failed.append(name)
        continue
    args = [native/"lean.exe","-j1","-DElab.async=false","--json","-o",name+".olean",file.name]
    if name == "E19Gallai":
        args.insert(2,"-DwarningAsError=true")
    try:
        output = run(name,args,stage)
    except subprocess.CalledProcessError:
        failed.append(name)
        continue
    info = [json.loads(x) for x in output.splitlines() if x.strip()]
    for j in info:
        if "depends on axioms: [" in j.get("data",""):
            ax = re.search(r"depends on axioms: \[(.*?)\]",j["data"])
            assert ax and set(ax[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}, (name,j)
    if name in ("GallaiCritical","E19Gallai"):
        expected = "GallaiCritical.gallai_join_of_critical_le" if name == "GallaiCritical" else "E19Gallai.six_critical_join"
        assert any("'"+expected+"'" in j.get("data","") and "axioms" in j.get("data","") for j in info)
    summary[name] = {"sha256":hashlib.sha256(source).hexdigest(),"warnings":sum(j.get("severity")=="warning" for j in info)}
(result/"receipt.json").write_text(json.dumps({"worker":head,"donor":"lluiseriksson/erdos-lovasz-tihany-4-4-alpha-3-lean4","donor_commit":"b73d8b8b4f6a402de2e387f59561c67a2f217471","license":"MIT","source_toolchain":"4.31.0","target_version":version,"modules":summary,"failed_or_dependent":failed},indent=2))
if failed:
    raise SystemExit("Failed or dependent modules: "+", ".join(failed))
