"""Bind physical six-site realizations to the normalized lookup used by the nine-site checks."""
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
compiled=work/"lookup"
compiled.mkdir()
subprocess.run([sys.executable,str(source/"emit_complete_six_orbits.py"),str(packet/"certificates/models.tsv"),str(compiled)],check=True)
for n in ("DenseProjection","DenseOrbit","DenseSixRetained","DenseSixPhysical","DenseFiveColourFace"):
    shutil.copyfile(source/(n+".lean"),compiled/(n+".lean"))
subprocess.run([sys.executable,str(source/"universal-terminals/emit_terminals.py"),str(compiled)],check=True)
for name in ("FourNineTerminals","FourNineTerminalGeometry","MarkedTerminalGeometry"):
    shutil.copyfile(source/"four-terminals"/(name+".lean"),compiled/(name+".lean"))
shutil.copyfile(source/"universal-terminals/UniversalNineTerminalGeometry.lean",compiled/"UniversalNineTerminalGeometry.lean")
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
existing=[str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(compiled),*map(str,locations),*existing]))
report={"compiler":version,"release_sha256":digest(release),"checked_obstruction_sources":617,
        "providers":[records[n] for n in required],"modules":[]}
modules=["DenseSixRetained","DenseProjection","DenseOrbit",*["DenseTable"+str(i) for i in range(15)],"DenseAllSix","DenseSixPhysical","DenseFiveColourFace"]
modules=["FourNineTerminals","FourNineTerminalGeometry","MarkedTerminalGeometry",
    "UniversalNineTerminalGeometry","UniversalNineTerminalPatterns",
    *["UniversalNineTerminalGroup"+str(i) for i in range(15)],"UniversalNineTerminals",*modules]
for n in modules:
    p=compiled/(n+".lean")
    cmd=["lean","-j1","-o",n+".olean",p.name]
    run=subprocess.run(cmd,cwd=compiled,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print("+"," ".join(cmd),"\n",run.stdout,flush=True)
    (out/(n+".log")).write_text(run.stdout)
    row={"name":n,"source":digest(p),"command":cmd,"exit_code":run.returncode,"stdout":run.stdout}
    if run.returncode==0:
        row["object"]=digest(compiled/(n+".olean"))
    report["modules"].append(row)
    (out/"six-physical-grade.json").write_text(json.dumps(report,indent=2)+"\n")
    run.check_returncode()
    if n.startswith("UniversalNineTerminal") or n in ("DenseSixPhysical","DenseSixRetained","DenseFiveColourFace"):
        subprocess.run([sys.executable,str(packet/"checks/audit_lean_log.py"),str(p),str(out/(n+".log"))],check=True)
        for th in re.findall(r"^#print axioms (\S+)",p.read_text(),re.M):
            assert "'"+th+"'" in run.stdout
