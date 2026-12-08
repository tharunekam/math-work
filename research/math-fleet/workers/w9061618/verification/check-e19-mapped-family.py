"""Run the pinned native kernel on the exact checked-in color transport source."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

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
lib = formal / ".lake/build/lib/lean"
lib.mkdir(parents=True,exist_ok=True)
stats = {}
for name, ns, declarations in [
    ("E19PencilFinset","E19PencilFinset",["masks_eq_spokes"]),
    ("E19Incidence","E19Incidence",["normalize_extension"]),
    ("E19Canonical","E19Canonical",["represent"]),
    ("E19MaskKey","E19MaskKey",["bit_key","equal_key_multiset"]),
    ("E19Transpose","E19Transpose",["reconstruct"]),
    ("E19Unordered","E19Unordered",["normalize","trans"]),
    ("E19ColorTransport","E19Certificate",["completion_large","cover_completion","mapped_mem","color_of_table"]),
    ("E19MaskTable","E19MaskTable",["table_sound"]),
    ("E19Packed","E19Packed",["sixSeven_checked"]),
    ("E19PackedSound","E19Packed",["coloring_of_packed","six_seven_model_coloring"]),
    ("E19MappedFamily","E19MappedFamily",["transport","color_represented"]),
]:
    path = "research/math-fleet/workers/w9061618/research/" + name + ".lean"
    src = subprocess.check_output(["git","show","HEAD:" + path], cwd=repo)
    assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b",src)
    file = formal / (name + ".lean")
    file.write_bytes(src)
    out = run(name,[native/"lake.exe","env",native/"lean.exe","-j1","-DwarningAsError=true","-DElab.async=false","--json","-o",lib/(name+".olean"),file.name],formal)
    audits = [json.loads(line)["data"] for line in out.splitlines() if line.strip()]
    for t in declarations:
        only = [s for s in audits if "'" + ns + "." + t + "'" in s]
        assert len(only)==1, (t,only)
        ax = re.search(r"depends on axioms: \[(.*?)\]",only[0])
        assert "does not depend on any axioms" in only[0] or (ax and set(ax[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"})
    stats[name] = {"source_sha256":hashlib.sha256(src).hexdigest(),"audits":audits}
(result/"receipt.json").write_text(json.dumps({"commit":head,"version":version,"modules":stats},indent=2))
