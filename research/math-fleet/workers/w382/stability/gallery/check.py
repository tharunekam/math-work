"""Compile the named geometric families and audit the canonical upper-bound theorem."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

here = Path(__file__).resolve().parent
build = Path(sys.argv[1]).resolve()
environment = os.environ.copy()
environment["LEAN_PATH"] = os.pathsep.join([str(build)] + [
    str(Path(p).resolve()) for p in environment["LEAN_PATH"].split(os.pathsep) if p
])


def run(args, name):
    (build / (name+".command")).write_text(" ".join(args)+"\n")
    path = build / (name+".log")
    with path.open("w") as log:
        result = subprocess.run(args, cwd=build, env=environment, stdout=log, stderr=subprocess.STDOUT)
    data = path.read_text()
    if result.returncode or re.search(r"\b(?:error|warning):", data):
        raise RuntimeError(f"{name}: exit {result.returncode}\n{data[-6000:]}")
    return data


def compile_mod(name):
    source = (build / (name+".lean")).read_text()
    assert not re.search(r"\b(?:sorry|admit|native_decide|sorryAx|implemented_by)\b|^\s*axiom\s",source,re.M)
    run(["lean","-DwarningAsError=true","-j1","-o",name+".olean",name+".lean"],name)


version = run(["lean","--version"], "version").strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
for module, source in [("CanonicalBridge",here.parent.parent/"extrema"/"CanonicalBridge.lean"),
                       ("PositiveFamilies",here/"PositiveFamilies.lean")]:
    shutil.copyfile(source,build/(module+".lean"))
    compile_mod(module)
groups = sorted(p.stem for p in build.glob("PositiveGroup*.lean"))
assert len(groups) == 22
with ThreadPoolExecutor(max_workers=2) as pool:
    list(pool.map(compile_mod,groups))
compile_mod("PositiveGallery")
decls = ["subset_of_covered","noFour_of_canonical","Family.upper","gallery_checked","gallery_upper"]
namespace = "Erdos142Interval90.PositiveFamilies."
(build/"AuditGallery.lean").write_text("import PositiveGallery\n"+"".join("#print axioms "+namespace+d+"\n" for d in decls))
stdout = run(["lean","--json","AuditGallery.lean"],"AuditGallery")
actual = {}
for line in stdout.splitlines():
    msg = json.loads(line)
    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",msg["data"].strip())
    assert msg["severity"] == "information" and match
    names = sorted(x.strip() for x in (match[2] or "").split(",") if x.strip())
    assert set(names) <= {"propext","Classical.choice","Quot.sound"}
    actual[match[1]] = names
assert set(actual) == {namespace+d for d in decls}
receipt = dict(worker=os.environ["GITHUB_SHA"],version=version,centres=110,rows=5500,groups=22,exports=actual,exit_status=0)
(build/"gallery-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,indent=2))
