"""Verify the complete 1601-obstruction geometric transfer and the four-colour spoke extension interface."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

source=Path(__file__).resolve().parent
packet=Path(sys.argv[1]).resolve()
work=Path(sys.argv[2]).resolve()
out=Path(sys.argv[3]).resolve()
out.mkdir(parents=True,exist_ok=True)
work.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(packet/"certificates"))
from assemble_nine_ten import NAMES, RETAINED_SLOT, digest, restore, slot
release=packet/"certificates/nine-ten-checked-release.json"
assert digest(release)=="e9004b9eb6299d1250ffefe9bd3955d204e9702eaee84a1d48868c706a33cf89"
spec=json.loads(release.read_text())
records={slot(r["name"]):r for r in spec["artifacts"]}
assert set(records)==set(NAMES)
required=[n for n in NAMES if n!=RETAINED_SLOT]
assert len(required)==12
with TemporaryDirectory(dir=work) as tmp:
    locations=[restore(records[n],work/n,Path(tmp)) for n in required]
sources={}
for folder in locations:
    for f in folder.rglob("*.lean"):
        key=f.relative_to(folder).as_posix()
        actual=digest(f)
        if key in sources and sources[key]!=actual:
            raise ValueError("conflicting restored source "+key)
        sources[key]=actual
audit=json.loads((packet/"certificates/indexed-six-source-hashes.json").read_text())
assert audit["patterns"]==4835 and len(audit["source_sha256"])==617
assert all(sources.get(n)==value for n,value in audit["source_sha256"].items())
assert any((loc/"AllSixRootObstructions.olean").is_file() for loc in locations)
assert any((loc/"EarlyGeometryApplied.olean").is_file() for loc in locations)
assert any((loc/"SixBounds.olean").is_file() for loc in locations)
compiled=work/"sharp-nine"
compiled.mkdir()
atlas=source.parent.parent/"four-colour-amalgamation"
catalogue=packet/"certificates/models.tsv"
for name in ["emit_lean","emit_geometry"]:
    subprocess.run([sys.executable,str(atlas/(name+".py")),str(catalogue),str(compiled),str(source)],check=True)
for name in ["emit_trials","emit_star_links","emit_masks","emit_matching","emit_projected_families","emit_closed_seven","emit_closed_matching"]:
    subprocess.run([sys.executable,str(source/(name+".py")),str(catalogue),str(compiled)],check=True)
for name in ["AmalgamationBatch","AmalgamationGeometry","AmalgamationTransport"]:
    shutil.copyfile(atlas/(name+".lean"),compiled/(name+".lean"))
for p in source.glob("*.lean"):
    shutil.copyfile(p,compiled/p.name)
for name in ["DoubleMatchingSelection","RareEdgeDeletion","MatchingEndpoints","NineSpokeWeight"]:
    shutil.copyfile(source.parent/"rare-deletions"/(name+".lean"),compiled/(name+".lean"))
shutil.copyfile(source.parent/"DenseSixRetained.lean",compiled/"DenseSixRetained.lean")
shutil.copyfile(packet/"certificates/canonical-geometry/NineClassifiedDistances.lean",compiled/"NineClassifiedDistances.lean")
shutil.copyfile(Path(sys.argv[4]),compiled/"ScarceColourCover.lean")
witness=Path(sys.argv[5])
for name in ["TriangularRareExamples","FourDistanceWitness","NineTenModels","TriangularModels"]:
    shutil.copyfile(witness/(name+".lean"),compiled/(name+".lean"))
assert digest(compiled/"TriangularRareExamples.lean")=="20838275ef5a517d85ef9061b6b162b10e9687125a35f9ea4e272668826ad0e8"
targets=sys.argv[6].split(",") if len(sys.argv)>6 else ["NineThreeRareSharp"]
assert all(re.fullmatch(r"Nine(?:ThreeRare(?:Sharp)?|Closed(?:Matching|Seven)(?:All|[0-9]+)|TwoMatchings|MatchingNumerics|MatchingBalance|MatchingSystem)",n) for n in targets)
modules=[]
seen=set()
def insert(name):
    if name in seen:return
    seen.add(name)
    source=compiled/(name+".lean")
    for dep in re.findall(r"^(?:public )?import ([A-Za-z][A-Za-z0-9_.]*)",source.read_text(encoding="utf-8"),re.M):
        if (compiled/(dep+".lean")).is_file():insert(dep)
    modules.append(name)
for name in targets:insert(name)
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
existing=[str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(compiled),*map(str,locations),*existing]))
report={"compiler":version,"release_sha256":digest(release),"targets":targets,"providers":[records[n] for n in required],"modules":[]}
for n in modules:
    p=compiled/(n+".lean")
    assert not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b",p.read_text()),n
    cmd=["lean","-j1","-o",n+".olean",p.name]
    print("+"," ".join(cmd),flush=True)
    run=subprocess.run(cmd,cwd=compiled,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(run.stdout,flush=True)
    log=out/(n+".log")
    log.write_text(run.stdout)
    row={"name":n,"source":digest(p),"command":cmd,"exit_code":run.returncode,"stdout":run.stdout}
    if run.returncode==0: row["object"]=digest(compiled/(n+".olean"))
    report["modules"].append(row)
    (out/"full-sharp-nine-kernel.json").write_text(json.dumps(report,indent=2)+"\n")
    run.check_returncode()
    subprocess.run([sys.executable,str(packet/"checks/audit_lean_log.py"),str(p),str(log)],check=True)
    for th in re.findall(r"^#print axioms (\S+)",p.read_text(),re.M):
        assert "'"+th+"'" in run.stdout

facets=[p.name for n in modules for p in compiled.glob(n+".*") if p.suffix==".lean" or ".olean" in p.suffixes]
(out/"source-and-object-hashes.json").write_text(json.dumps({n:digest(compiled/n) for n in sorted(facets)},indent=2)+"\n")
(out/"inventory.txt").write_text("\n".join(sorted(facets))+"\n")
subprocess.run(["tar","--zstd","-cf",str(out/"sharp-nine-certified-imports.tar.zst"),"-C",str(compiled),"-T",str(out/"inventory.txt")],check=True)
