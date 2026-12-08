"""Check the nine explicit original conic charts against unaltered stock Lean and pinned Mathlib."""
from hashlib import sha1,sha256
from pathlib import Path
import json,os,re,shutil,subprocess,sys
project,work,receipt=map(lambda n:Path(n).resolve(),sys.argv[1:])
work.mkdir(parents=True,exist_ok=True);receipt.mkdir(parents=True,exist_ok=True)
packet=Path(__file__).resolve().parent;finite=packet.parents[1]/"finite"
def git(cwd,*args):return subprocess.check_output(["git","-C",str(cwd),*args],text=True).strip()
version=subprocess.check_output(["lean","--version"],text=True).strip()
formal=git(project,"rev-parse","HEAD");mathlib=git(project/".lake/packages/mathlib","rev-parse","HEAD")
assert formal=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and mathlib=="0df444a360eaa60ab8c11dca51a86af692955474"
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
modules=["ReflectedSparseCore","ReflectedGramCore","GramConsequenceTrace","PositiveGramPacket","PhysicalConicGramCore","PhysicalConicParameterCore","PhysicalConicPackets","ReflectedSparseSoundness","GramConsequenceSoundness","PlanarGram","MixedGram","PositiveGramPacketSoundness","PhysicalGramEliminants","PhysicalConicGramSoundness","PhysicalConicParameterSoundness","OriginalSevenConicParameter","PhysicalConicCases","RealRootCoverCore","RealRootCoverPolynomial","ActualLengthProjection","EquilateralFrameMetric","PhysicalConicCoordinateCore","PhysicalConicCoordinatePackets","PhysicalConicCoordinateSoundness","PhysicalConicCoordinateCases","ConicObserverEquations","ConicObserverPolynomials","ConicObserverCalibration","ConicObserverCalibrationCases","ConicObserverPolynomialSoundness","PhysicalConicObserverSoundness","PhysicalConicObserverCases","ConicPolynomialReduction","ConicPolynomialReductionSoundness"]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",*sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))])),LEAN_NUM_THREADS="1")
record={"worker":git(packet,"rev-parse","HEAD"),"lean":version,"formal":formal,"mathlib":mathlib,"modules":{}}
all_ok=True
for name in modules:
    folder=packet if (packet/(name+".lean")).is_file() else finite
    oid=git(folder,"rev-parse","HEAD:./"+name+".lean")
    raw=subprocess.check_output(["git","-C",str(folder),"cat-file","blob",oid])
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==oid
    (work/(name+".lean")).write_bytes(raw)
    cmd=["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
    proc=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (receipt/(name+".log")).write_bytes(proc.stdout);out=proc.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
    ax={a:[q.strip() for q in qs.split(",") if q.strip()] for a,qs in re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out,re.M)}
    expected={line.split()[2] for line in raw.decode().splitlines() if line.startswith("#print axioms ")}
    ok=(proc.returncode==0 and expected<=set(ax) and all(set(s)<={"propext","Classical.choice","Quot.sound"} for s in ax.values()) and "sorryAx" not in out)
    critical=ok and "warning:" not in out
    record["modules"][name]={"source_blob":oid,"cmd":cmd,"exit_status":proc.returncode,"stdout_sha256":sha256(proc.stdout).hexdigest(),"axioms":ax,"accepted":critical}
    if proc.returncode==0:
        bb=(work/(name+".olean")).read_bytes();record["modules"][name]["olean_sha256"]=sha256(bb).hexdigest()
        for f in work.glob(name+".*"):shutil.copyfile(f,receipt/f.name)
    (receipt/"receipt.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    print(name,proc.returncode,out,flush=True)
    if not critical:all_ok=False
sys.exit(0 if all_ok else 1)
