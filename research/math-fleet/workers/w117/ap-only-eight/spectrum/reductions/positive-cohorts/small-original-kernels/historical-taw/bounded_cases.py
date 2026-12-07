"""Collect only completed source-verified original traces. Time/word limits leave explicit partial records."""
import gzip,hashlib,json,os,shutil,subprocess,sys,time
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
root=Path(sys.argv[1]).resolve(); work=Path(sys.argv[2]).resolve(); guards=json.loads(Path(sys.argv[3]).read_text())
check=Path(sys.argv[4]).resolve(); cap=int(sys.argv[5]); maximum_seconds=int(sys.argv[6])
work.mkdir(parents=True,exist_ok=True)
for rec in guards:
    i=rec["id"]
    p=work/str(i);p.mkdir(exist_ok=True)
    if (p/"verdict.json").exists():continue
    (p/"guard.json").write_text(json.dumps(rec)+"\n")
    subprocess.run(["node",str(root/"original_rup.cjs"),"prepare",str(p/"guard.json"),str(p)],check=True,stdout=subprocess.DEVNULL)
    env=dict(os.environ,W117_TAW_TRACE=str(p/"tree.i16le"),W117_TAW_MAX_WORDS=str(cap))
    begun=time.monotonic()
    if (p/"reduced.cnf").exists():
        with (p/"producer.log").open("wb") as log:
            try:r=subprocess.run([str(root/"traced-taw"),str(p/"reduced.cnf"),"-nil"],stdout=log,stderr=subprocess.STDOUT,env=env,timeout=maximum_seconds)
            except subprocess.TimeoutExpired:
                status=124
            else:status=r.returncode
    else:status=20
    duration=time.monotonic()-begun
    a=(p/"tree.i16le").read_bytes() if (p/"tree.i16le").exists() else b""
    case={"id":i,"guard":rec["guard"],"producer_exit":status,"producer_seconds":round(duration,4),"emitted_words":len(a)//2,"raw_sha256":sha(a),"native":False,"ordinary_lean":False}
    if status==20:
        with (p/"independent.log").open("wb") as log:
            subprocess.run(["node",str(root/"original_rup.cjs"),"check",str(p/"guard.json"),str(p)],stdout=log,stderr=subprocess.STDOUT,check=True)
        with (p/"lrat-trim.log").open("wb") as log:
            cmd=[str(check),"--forward","--no-trim","--rup",str(p/"check.cnf"),str(p/"original-plus-guard.lrat")]
            rr=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
        assert rr.returncode==20,(i,rr.returncode)
        case.update(json.loads((p/"source-replay.json").read_text()))
        case.update(native=True,external_lrat_trim=rr.returncode,checker_sha256=sha(check.read_bytes()),guarded_input_sha256=sha((p/"check.cnf").read_bytes()),toolchain="upstream lrat-trim 423194927df747528d5b7364806b5b77b2660c12")
        for name in ["tree.i16le","original-only-additions.lrat"]:
            data=(p/name).read_bytes();compressed=gzip.compress(data,compresslevel=6,mtime=0)
            (p/(name+".gz")).write_bytes(compressed)
            case[name+"_gzip_sha256"]=sha(compressed)
        print("STRICT_ORIGINAL",i,case["words"],case["positive_additions"],case["positive_hints"],flush=True)
    else:
        assert status==124,(i,status)
        if a:(p/"partial.i16le.gz").write_bytes(gzip.compress(a,compresslevel=6,mtime=0))
    (p/"verdict.json").write_text(json.dumps(case,indent=2)+"\n")
    for n in ["reduced.cnf","check.cnf","original-plus-guard.lrat","original-only-additions.lrat","tree.i16le"]:
        (p/n).unlink(missing_ok=True)
