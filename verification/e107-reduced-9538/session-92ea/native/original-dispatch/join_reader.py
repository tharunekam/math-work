"""Rebuild the shared 49 blocks and consume the resulting exact equality in the original reader."""
import argparse, hashlib, json, os, runpy, shutil, subprocess, sys, tarfile
from pathlib import Path
from datetime import datetime, timezone

def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
def fp(p):
    b=p.read_bytes()
    return {"bytes":len(b),"sha256":sha(b),"git_blob":blob(b)}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ["repo","runtime","out"]:ap.add_argument("--"+arg,required=True,type=Path)
    ap.add_argument("--limit",type=int,default=1400)
    args=ap.parse_args()
    repo,runtime,out=[p.resolve() for p in (args.repo,args.runtime,args.out)]
    out.mkdir(parents=True,exist_ok=False)
    base=repo/"verification/e107-reduced-9538"
    shared=base/"session-b95b/numeric/canonical-chunks-proposal/separate"
    own=base/"session-92ea/native/reader-packed"
    projection=base/"session-92ea/native/projection-v2.tar.gz"
    require(sha(projection.read_bytes())=="388364cd52fbc436fc59585ac662a1d40cd5d01b8bcf63c51024713d86221b7a","Archive mismatch")
    with tarfile.open(projection) as t:
        code=t.extractfile("native-harness/verify_exact_core.py").read()
    require(sha(code)=="1b3a684941eaddab5ac14d4fa5f3a66620b3985b383adf00ec3f6a7b47f485b4","Helper mismatch")
    (out/"helper.py").write_bytes(code)
    helper=runpy.run_path(str(out/"helper.py"),run_name="reader_evidence")
    pins=helper["BINARY_HASHES"]
    def checkbins():
        for name,h in pins.items():
            require(sha((runtime/"bin"/name).read_bytes())==h,"Binary mismatch: "+name)
    checkbins()
    env=dict(os.environ,LEAN_PATH=str(out),LEAN_SYSROOT=str(runtime),LEAN_NUM_THREADS="1",LD_LIBRARY_PATH=str(runtime/"lib/lean")+":"+str(runtime/"lib"))
    version=subprocess.check_output([str(runtime/"bin/lean"),"--version"],env=env,text=True).strip()
    require(helper["COMMIT"] in version and "4.33.1" in version,"Lean build differs")
    receipt={"scope":"source_bound_Init_projection_original_dispatch_not_registered_H2","canonical_acceptance":False,
             "session":"sess-20261210-0026-92ea","runtime":version,"binaries":pins,"modules":[],
             "shared_sources":"session-b95b original separate modules","status":"started","unconditional_indices":[]}
    def persist():
        helper["record"](out/"receipt.json",receipt)
    persist()
    old=shared/"individual-receipts.json"
    require(blob(old.read_bytes())=="a58e3f08fcbd62b89338a63367446ba39e8bb375","Source-binding receipt differs")
    prior=json.loads(old.read_bytes())
    bound={r["module"]:r["source_sha256"] for r in [prior["core"],*prior["blocks"]]}
    require(len(bound)==50,"50 dependency bindings expected")
    additional={"Symbolic":"18971eaaac7533459ac9dc45c8265de00a5e1a61","Bridge":"62ff6a4a68a1926c3250cce8ece842fd0f212344"}
    modules=["ChunkCore"]+["Block"+str(i) for i in range(49)]+["Symbolic","Bridge"]
    for m in modules:
        src=shared/(m+".lean")
        b=src.read_bytes()
        require(sha(b)==bound[m] if m in bound else blob(b)==additional[m],"Source differs: "+m)
        (out/src.name).write_bytes(b)
    extractor=own/"extract_reader.py"
    require(blob(extractor.read_bytes())=="edf8ba2e3f0580c5f27210595e6a3e7b9fa90c47","Extractor differs")
    assembled=out/"CaseZero.lean"
    subprocess.run([sys.executable,str(extractor),str(own/"ExactReaderPacked.lean"),str(out/"ChunkCore.lean"),str(assembled),"--joined","Bridge"],check=True)
    require(sha(assembled.read_bytes())=="99c517d7ff5983be9289eff7cebb4c3bd5636e9338c9686636a9df43ad5dfbfb","Assembled reader differs")
    with assembled.open("a") as handle:
        handle.write("""
namespace OMA.E107CompactProof
theorem original_zero : e107DispatchCase 0 :=
  dispatch_zero_of_packed packedRows_eq
#print axioms original_zero
end OMA.E107CompactProof
""")
    modules.append("CaseZero")
    object_hashes={}
    for m in modules:
        src=out/(m+".lean")
        obj=out/(m+".olean")
        require(not obj.exists(),"Unexpected pre-existing object "+m)
        row={"module":m,"source":fp(src),"commands":[],"accepted":False}
        receipt["modules"].append(row)
        names=[]
        prefix="OMA.E107CompactProof."
        if m.startswith("Block"):names=[prefix+"b"+m[5:]]
        if m=="Symbolic":names=[prefix+"allBlocks"]
        if m=="Bridge":names=[prefix+"packedRows_eq"]
        if m=="CaseZero":
            names=["_private.CaseZero.0."+prefix+n for n in ["readClause_push_last","traceChecks_singleton","withParents_reader","traceChecks_singleton_reader","cached_zero_accepts","complete_zero_of_agreement","caseDB_packed_reader","zero_packed_values","zero_agreement_of_packed","dispatch_zero_of_packed"]]+[prefix+"original_zero"]
        flags=["-j1","-s65536","-M"+str(args.limit),"-DElab.async=false","-DwarningAsError=true"]
        if m=="CaseZero":flags+=["-DautoImplicit=false"]
        print("start",m,flush=True)
        persist()
        for phase,argv in [("compile",[str(runtime/"bin/lean"),*flags,"-o",obj.name,src.name]),("kernel",[str(runtime/"bin/leanchecker"),"-v",m])]:
            cmd=helper["command"](argv,out,env,out/"logs"/m,phase,180)
            cmd["raw_output"]=Path(cmd["log"]).read_text(errors="replace")
            row["commands"].append(cmd)
            persist()
            if not helper["succeeded"](cmd):
                print(cmd["raw_output"][-3000:],flush=True)
                raise RuntimeError("Failed "+m+" "+phase+" exit "+str(cmd["exit_code"]))
            require(row["source"]==fp(src),"Source changed: "+m)
            if phase=="compile":
                row["axioms"]={n:helper["axioms"](Path(cmd["log"]),n) for n in names}
                require(obj.is_file() and obj.stat().st_size>0,"Missing object")
                object_hashes[m]=fp(obj)
            require(object_hashes[m]==fp(obj),"Object changed: "+m)
        row["object"]=object_hashes[m]
        row["accepted"]=True
        persist()
        print("verified",m,flush=True)
    for m,expected in object_hashes.items():require(fp(out/(m+".olean"))==expected,"Dependency changed: "+m)
    checkbins()
    require(len(receipt["modules"])==53 and all(r["accepted"] for r in receipt["modules"]),"Incomplete replay")
    receipt.update({"status":"source_bound_original_dispatch_zero_verified","unconditional_indices":[0]})
    persist()
    print(json.dumps({"status":receipt["status"],"source":receipt["modules"][-1]["source"],"canonical_acceptance":False}),flush=True)

if __name__=="__main__":main()
