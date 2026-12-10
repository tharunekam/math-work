"""Individually audit original non-reconstructed dispatch cases on the checked module graph."""
from pathlib import Path
import argparse, hashlib, json, os, runpy, subprocess

def require(ok, msg):
    if not ok: raise RuntimeError(msg)

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for opt in ["root","runtime","profile"]:
        ap.add_argument("--"+opt,type=Path,required=True)
    ap.add_argument("--limit",type=int,default=1400)
    a=ap.parse_args()
    root,rt,profile=[p.resolve() for p in [a.root,a.runtime,a.profile]]
    require(sha(profile)=="99a67ecba62a86ccc65d9163baf2c58e4241c8517a03385c6d4aef809857977a","Classification mismatch")
    src=json.loads(profile.read_text())
    compact=[x["index"] for x in src["compact_cases"] if x["index"]!=0]
    split=[x for x in src["split_indices"] if x!=5]
    require(len(set(compact+split+[0,5]))==143 and len(compact)==100 and len(split)==41,"Wrong case partition")
    sample=json.loads((root/"OriginalSamples.json").read_text())
    assembly=json.loads((root/"receipt.json").read_text())
    require(sample["accepted"] and sample["assembly_receipt_sha256"]==sha(root/"receipt.json"),"Invalid sample module")
    require(sample["source_sha256"]=="d3325432c4254c10124bb9c7bfe75d2d5c05703e9622080bf437c130861cb3b0","Wrong sample theorem")
    require(len(assembly["modules"])==53 and all(r["accepted"] for r in assembly["modules"]),"Unverified assembly")
    hp=root/"helper.py"
    require(sha(hp)=="1b3a684941eaddab5ac14d4fa5f3a66620b3985b383adf00ec3f6a7b47f485b4","Helper mismatch")
    helper=runpy.run_path(str(hp),run_name="original_dispatch_logging")
    env=dict(os.environ,LEAN_PATH=str(root),LEAN_SYSROOT=str(rt),LEAN_NUM_THREADS="1",
             LD_LIBRARY_PATH=str(rt/"lib/lean")+":"+str(rt/"lib"))
    def verifydeps():
        for row in assembly["modules"]:
            for ext,key in [(".lean","source"),(".olean","object")]:
                require(sha(root/(row["module"]+ext))==row[key]["sha256"],"Dependency mismatch")
        require(sha(root/"OriginalSamples.lean")==sample["source_sha256"],"Sample source mismatch")
        require(sha(root/"OriginalSamples.olean")==sample["objects"]["OriginalSamples.olean"]["sha256"],"Sample object mismatch")
        for n,h in helper["BINARY_HASHES"].items():
            require(sha(rt/"bin"/n)==h,"Binary mismatch")
    verifydeps()
    version=subprocess.check_output([str(rt/"bin/lean"),"--version"],text=True,env=env).strip()
    require(version==assembly["runtime"],"Runtime mismatch")
    out=root/"finite.json"
    require(out.exists(),"Expected interrupted attempt")
    result=json.loads(out.read_text())
    require(result["failed_here"]==[904] and result["verified_here"]==(compact+split)[:138],"Unexpected finite state")
    row=result["records"][-1]
    require(row["i"]==904 and not row["accepted"] and row["phases"][0]["exit_code"]==0 and row["phases"][1]["exit_code"]==-9,"Unexpected termination")
    require(result["sample_receipt_sha256"]==sha(root/"OriginalSamples.json") and result["runtime"]==version,"Binding mismatch")
    require(sha(root/"OriginalIndex904.lean")==row["source_sha256"]=="0cefc2bce6125c4ffc82e062664861d30148b2e257c4eb08bc6bc4b97231245c","904 source mismatch")
    require(sha(root/"OriginalIndex904.olean")==row["objects"]["OriginalIndex904.olean"]["sha256"]=="e50550049e822510d8597a6b238d69644d9fd7964c44e5df297714ecf3e73905","904 object mismatch")
    require(sha(Path(row["phases"][0]["log"]))==row["phases"][0]["log_sha256"],"compiler log mismatch")
    require(helper["axioms"](Path(row["phases"][0]["log"]),row["theorem"])==row["axioms"],"axiom binding mismatch")
    prior=row["phases"][1]
    cmd=helper["command"]([str(rt/"bin/leanchecker"),"-v","OriginalIndex904"],root,env,root/"logs"/"OriginalIndex904Retry","kernel",150)
    cmd["raw_output"]=Path(cmd["log"]).read_text(errors="replace")
    require(helper["succeeded"](cmd),"904 retry failed")
    require(sha(root/"OriginalIndex904.lean")==row["source_sha256"] and helper["artifacts"](root,"OriginalIndex904")==row["objects"],"904 changed")
    verifydeps()
    result["interrupted_attempt"]=prior
    row["phases"][1]=cmd
    row["accepted"]=True
    result["verified_here"].append(904)
    result["failed_here"]=[]
    print("verified 904 replay after SIGKILL",flush=True)
    def persist():
        helper["record"](out,result)
    persist()
    for i in [910,963]:
        name="OriginalIndex"+str(i)
        theorem="original_index_"+str(i)
        source=root/(name+".lean")
        require(not source.exists() and not (root/(name+".olean")).exists(),"Existing module: "+name)
        source.write_text(f"""import OriginalSamples
namespace OMA.E107CompactProof
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem {theorem} : E107ExactAccess.e107DispatchCase {i} :=
  original_of_reader [{i}] (by decide +kernel) {i} List.mem_cons_self
#print axioms {theorem}
end OMA.E107CompactProof
""")
        row={"i":i,"module":name,"source_sha256":sha(source),"theorem":"OMA.E107CompactProof."+theorem,
             "kind":"compact" if i in compact else "split","phases":[],"accepted":False}
        result["records"].append(row)
        persist()
        for label,argv in [("compile",[str(rt/"bin/lean"),"-j1","-s65536","-M"+str(a.limit),"-DElab.async=false","-DautoImplicit=false","-DwarningAsError=true","-o",name+".olean",source.name]),("kernel",[str(rt/"bin/leanchecker"),"-v",name])]:
            cmd=helper["command"](argv,root,env,root/"logs"/name,label,150)
            cmd["raw_output"]=Path(cmd["log"]).read_text(errors="replace")
            row["phases"].append(cmd)
            persist()
            if not helper["succeeded"](cmd):
                result["failed_here"].append(i)
                persist()
                print("failed",i,label,cmd["exit_code"],cmd["raw_output"][-900:],flush=True)
                if not result["verified_here"] or cmd["exit_code"]<0 or len(result["failed_here"])>=3:
                    raise RuntimeError("Stop on setup, resource, or repeated failure")
                break
            if label=="compile":
                row["axioms"]=helper["axioms"](Path(cmd["log"]),row["theorem"])
                row["objects"]=helper["artifacts"](root,name)
                require(name+".olean" in row["objects"],"Object missing")
            require(sha(source)==row["source_sha256"] and helper["artifacts"](root,name)==row["objects"],"Source or object differs")
        else:
            verifydeps()
            row["accepted"]=True
            result["verified_here"].append(i)
            print("verified",i,len(result["verified_here"]),flush=True)
        persist()
    result["all_143_checked"]=len(result["verified_here"])==141 and not result["failed_here"]
    persist()
    require(result["all_143_checked"],"Some finite cases remain unchecked")

if __name__=="__main__":main()
