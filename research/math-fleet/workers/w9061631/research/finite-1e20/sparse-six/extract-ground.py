"""Extract unchanged closed computations from the pinned exact registered candidate."""
from pathlib import Path
import hashlib,json,re,sys
source,out=map(Path,sys.argv[1:]); data=source.read_bytes()
assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\x00"+data).hexdigest()=="955d9a3558ebb6e67d1de96599e2b656c9bc3b8a"
text=data.decode().splitlines()
scopes={"SierpinskiSparseEntries","SierpinskiFused","SierpinskiFiniteRange17","SierpinskiBitmapRange17"}
decl=re.compile(r"^(?:private )?(def|structure|theorem|lemma) ([\w']+)")
core=["import Init","set_option maxRecDepth 100000","set_option maxHeartbeats 160000000"]
checks=[]; idx=0;ns=None
while idx<len(text):
    line=text[idx];idx+=1
    if line.startswith("namespace "):
        ns=line.split()[1];core.append(line);continue
    if line.startswith("end "):
        ns=None;core.append(line);continue
    m=decl.match(line)
    if not m:continue
    kind,name=m.groups();body=[line]
    while idx<len(text) and text[idx].startswith((" ","\t")):
        body.append(text[idx]);idx+=1
    if ns not in scopes or name=="good":continue
    if kind in ("def","structure"):
        core.extend(body+[""]);continue
    if ns=="SierpinskiSparseEntries" and name=="sound":
        core.extend(body+["#print axioms sound",""]);continue
    match=re.fullmatch(r"(safe|cert|validpat|validclip|linkedclip|passPart)([0-9]+)",name)
    if not match:continue
    formula=line.split(" : ",1)[1].split("=true := by decide +kernel")[0]
    assert line.endswith("=true := by decide +kernel"),name
    public="numerical_"+name
    core.extend(["def "+public+" : Bool := "+formula.strip(),""])
    checks.append((match[1],name,ns+"."+public))
    if name=="passPart134":
        core.append("end "+ns)
        break
out.mkdir(parents=True,exist_ok=True)
corepath=out/"KeyedNumerical.lean";corepath.write_text("\n".join(core).replace("ℕ","Nat")+"\n")
bins={}
for category,name,fact in checks:
    bins.setdefault(category,[]).append((name,fact))
assert {k:len(v) for k,v in bins.items()}=={"cert":19,"validpat":20,"passPart":135}
plans=[]
for category,group in bins.items():
    # Separate scanning chunks so the kernel releases its transient state between runs.
    size=5 if category=="passPart" else 16
    for start in range(0,len(group),size):
        rows=group[start:start+size];key=f"{category}-{start:03d}"
        chunk=["import KeyedNumerical","set_option maxRecDepth 100000","set_option maxHeartbeats 160000000","namespace NumericalReceipt"]
        for name,fact in rows:
            chunk.extend([f"theorem {name} : {fact}=true := by decide +kernel",f"#print axioms {name}"])
        chunk.append("end NumericalReceipt")
        (out/(key+".lean")).write_text("\n".join(chunk)+"\n")
        plans.append({"file":key+".lean","category":category,"assertions":[n for n,_ in rows]})
(out/"plan.json").write_text(json.dumps(plans,indent=2)+"\n")
print(json.dumps({"goals":len(checks),"declarations":{k:len(v) for k,v in bins.items()},"chunks":len(plans),"coreBytes":corepath.stat().st_size},indent=2))
