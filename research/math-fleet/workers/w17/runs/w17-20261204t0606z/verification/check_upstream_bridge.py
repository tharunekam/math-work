from pathlib import Path
import hashlib, json, os, re, secrets, shutil, subprocess, sys
work=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
evidence, upstream, formal, receipt = (work/s for s in ["evidence","upstream","formal","receipt"])
receipt.mkdir(exist_ok=True)
packet=evidence/"research/math-fleet/workers/w17/runs/w17-20261204t0606z"
module="OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1"
target="Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1"
expected="_root_.OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1"
fixed=["reductions/Erdos128.erdos_128.R2.lean","reductions/Erdos128.erdos_128.R2.H2.R2.lean","reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean","reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.lean","reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.lean"]
result={"official_target_accepted":False,"target_verified":False,"scope":"Actual canonical import; conditional result only","worker":os.environ["GITHUB_SHA"],"upstream":"3d473546596fc99e21f0ed42787ca7890b803522","formal":"9097e2f90e66d2f6244209cb1c07f7120d17ec53","source_chain":[],"commands":[]}
def call(argv,cwd,label,timeout,print_full=False):
    cp=subprocess.run(argv,cwd=cwd,capture_output=True,text=True,timeout=timeout)
    v={"argv":argv,"cwd":str(cwd),"exit_code":cp.returncode,"stdout":cp.stdout,"stderr":cp.stderr}
    (receipt/(label+".json")).write_text(json.dumps(v)+"\n")
    result["commands"].append({**{k:v[k] for k in ["argv","cwd","exit_code"]},"stdout_bytes":len(cp.stdout.encode()),"stderr_bytes":len(cp.stderr.encode())})
    if print_full: print("W17_BRIDGE_COMMAND="+json.dumps(v),flush=True)
    if cp.returncode: raise RuntimeError(label+": "+(cp.stdout+"\n"+cp.stderr)[-8000:])
    return cp.stdout.strip()
try:
    for path,key in [(evidence,"worker"),(formal,"formal"),(upstream,"upstream")]:
        if call(["git","rev-parse","HEAD"],path,"head-"+key,40)!=result[key]: raise ValueError("wrong head "+key)
    result["lean"]=call(["lean","--version"],formal,"version",60)
    if "4.33.1" not in result["lean"] or "819816b2" not in result["lean"]: raise ValueError("wrong compiler")
    mf=(formal/"lake-manifest.json").read_bytes()
    if hashlib.sha256(mf).hexdigest()!="c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9": raise ValueError("manifest")
    result["mathlib"]=[x["rev"] for x in json.loads(mf)["packages"] if x["name"]=="mathlib"][0]
    call(["lake","exe","cache","get"],formal,"cache",1500)
    for dep in json.loads(mf)["packages"]:
        if subprocess.check_output(["git","rev-parse","HEAD"],cwd=formal/".lake/packages"/dep["name"],text=True).strip()!=dep["rev"]: raise ValueError("package pin "+dep["name"])
    lib=formal/"OMAReductions";lib.mkdir(exist_ok=True)
    with (formal/"lakefile.toml").open("a") as fp:
        fp.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    for path in fixed:
        src=upstream/path
        bs=src.read_bytes();blob=hashlib.sha1(b"blob "+str(len(bs)).encode()+b"\0"+bs).hexdigest()
        expected_blob=call(["git","rev-parse","HEAD:"+path],upstream,"blob-"+src.stem,30)
        if blob!=expected_blob: raise ValueError("unexpected canonical bytes")
        result["source_chain"].append({"path":path,"blob":blob})
        dest=lib/("R_"+re.sub(r"[^A-Za-z0-9]","_",src.stem)+".lean")
        dest.write_bytes(bs)
    call(["lake","build",module],formal,"canonical-module",1800)
    src=(packet/"proofs"/(target+".lean")).read_text()
    result["worker_source_sha256"]=hashlib.sha256(src.encode()).hexdigest()
    oldsig="theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by"
    bridge="theorem MathFleetCanonicalVega.upstream_of_certified_interior (hres : _root_.MathFleetCanonicalVega.RemainingCertifiedInterior) : "+expected+" := by"
    if src.count(oldsig)!=1 or not src.endswith("  sorry\n") or len(re.findall(r"\bsorry\b",src))!=1: raise ValueError("wrong worker premise")
    src=src.replace(oldsig,bridge)[:-len("  sorry\n")]+"  exact hres w hw hsum h01 h34 h16 h47 hbal hdens hind hobs hcore hdeg hlight hfar hlit hbox hanti hmantel hshores hcollar hregions\n"
    if re.search(r"\b(sorry|admit|axiom|sorryAx|unsafe|native_decide)\b",src): raise ValueError("placeholder in conditional harness")
    nonce="W17_IMPORT_BRIDGE_"+secrets.token_hex(16)
    src+="\nexample : _root_.MathFleetCanonicalVega.RemainingCertifiedInterior → "+expected+" := _root_.MathFleetCanonicalVega.upstream_of_certified_interior\n#eval IO.println "+json.dumps(nonce)+"\n#print axioms MathFleetCanonicalVega.upstream_of_certified_interior\n"
    file=formal/"WorkerCanonicalConditional.lean"; file.write_text(src);(receipt/file.name).write_text(src)
    log=call(["lake","env","lean",str(file)],formal,"conditional",1800,True)
    if len(re.findall("(?m)^"+nonce+"$",log))!=1:raise ValueError("audit nonce")
    tail=log.split(nonce)[-1]; m=re.findall(r"'MathFleetCanonicalVega\.upstream_of_certified_interior' depends on axioms: \[([^\]]*)\]",tail)
    if len(m)!=1: raise ValueError("axiom report")
    result["axioms"]=[a.strip() for a in m[0].split(",") if a.strip()]
    if not set(result["axioms"])<={"Classical.choice","Quot.sound","propext"}: raise ValueError("axioms")
    result["conditional_checked"]=True
except Exception as exc:
    result["conditional_checked"]=False;result["error"]=str(exc)
finally:
    (receipt/"result.json").write_text(json.dumps(result,indent=2)+"\n");print("W17_BRIDGE_RECEIPT="+json.dumps(result),flush=True)
sys.exit(0 if result["conditional_checked"] else 1)
