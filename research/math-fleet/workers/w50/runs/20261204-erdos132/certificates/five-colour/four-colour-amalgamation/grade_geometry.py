"""Assemble all geometric anchor projections and terminal embeddings from immutable Lean sources."""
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
compiled=work/"amalgamation"
compiled.mkdir()
mode=sys.argv[4] if len(sys.argv)>4 else "ten-roots"
assert mode in {"ten-roots","all"}
subprocess.run([sys.executable,str(source/"emit_lean.py"),str(packet/"certificates/models.tsv"),str(compiled)],check=True)
subprocess.run([sys.executable,str(source/"emit_geometry.py"),str(packet/"certificates/models.tsv"),str(compiled)],check=True)
for n in ("AmalgamationBatch","AmalgamationGeometry","AmalgamationTransport","AmalgamationTenRoots"):
    shutil.copyfile(source/(n+".lean"),compiled/(n+".lean"))
# The independently established six-site theorem is needed only by the full induction.
if mode=="all":
    shutil.copyfile(source.parent/"dense-nine"/"DenseSixRetained.lean",compiled/"DenseSixRetained.lean")
all_blocks=json.loads((compiled/"blocks.json").read_text())
geometry=json.loads((compiled/"geometry-order.json").read_text())
levels=json.loads((source/"amalgamation.json").read_text())
if mode=="ten-roots":
    anchors={int(m):json.loads((source/"anchors"/f"level{m}.json").read_text()) for m in range(3,9)}
    target={"TerminalAtlas"+i for i in levels["10"]["one_deletion"]["charts"]}
    for chart in levels["10"]["one_deletion"]["charts"].values():
        m=8
        anchor=chart["anchor"]
        while True:
            target.add("AnchorAtlas"+str(anchor))
            prev=anchors[m][str(anchor)].get("predecessor")
            if prev is None: break
            anchor=prev["anchor"]
            m-=1
    blocks=[b for b in all_blocks if b["module"] in target]
    assert len(blocks)==21 and sum(b["inputs"] for b in blocks)==2544
    geometry=[name for name in geometry if name.removesuffix("Geometry") in target]
    assert len(geometry)==21
else:
    blocks=all_blocks
    assert len(blocks)==237 and sum(b["inputs"] for b in blocks)==23712
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
existing=[str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(compiled),*map(str,locations),*existing]))
report={"mode":mode,"compiler":version,"release_sha256":digest(release),"checked_obstruction_sources":617,
        "providers":[records[n] for n in required],"finite_branches":sum(b["inputs"] for b in blocks),"modules":[]}
modules=["AmalgamationBatch",*[b["module"] for b in blocks],"AmalgamationGeometry","AmalgamationTransport"]
if mode=="all": modules.append("DenseSixRetained")
modules+=geometry+["AmalgamationTenRoots"]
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
    (out/"amalgamation-geometry-grade.json").write_text(json.dumps(report,indent=2)+"\n")
    run.check_returncode()
    subprocess.run([sys.executable,str(packet/"checks/audit_lean_log.py"),str(p),str(log)],check=True)
    for th in re.findall(r"^#print axioms (\S+)",p.read_text(),re.M):
        assert "'"+th+"'" in run.stdout
