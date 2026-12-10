"""Generate a single proved-index theorem from accepted original-dispatch receipts."""
import argparse, json, hashlib, re
from pathlib import Path

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def require(b,m):
    if not b: raise ValueError(m)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root",required=True,type=Path)
    ap.add_argument("--snapshot",required=True,type=Path)
    ap.add_argument("--out",required=True,type=Path)
    ap.add_argument("--name",required=True)
    a=ap.parse_args()
    root=a.root
    require(re.fullmatch("[a-z_0-9]+",a.name),"Bad theorem name")
    data=json.loads(a.snapshot.read_bytes())
    require(data["sample_receipt_sha256"]==sha(root/"OriginalSamples.json"),"Unbound sample proof")
    prior=json.loads((root/"OriginalSamples.json").read_bytes())
    require(prior["accepted"] and prior["source_sha256"]==sha(root/"OriginalSamples.lean"),"Sample not accepted")
    require(prior["objects"]["OriginalSamples.olean"]["sha256"]==sha(root/"OriginalSamples.olean"),"Object mismatch")
    require(data["verified_previously"]==[0,5],"Incorrect seed cases")
    known={0:"(original_samples 0 (by decide))",5:"(original_samples 5 (by decide))"}
    imports=["import OriginalSamples"]
    for row in data["records"]:
        if not row["accepted"]:continue
        i=row["i"]
        require(i not in known and 0<=i<990,"Repeated or out-of-domain index")
        m="OriginalIndex"+str(i)
        require(row["module"]==m and row["theorem"]=="OMA.E107CompactProof.original_index_"+str(i),"Wrong declaration")
        require(set(row["axioms"])<={"Classical.choice","propext","Quot.sound"},"Unexpected axiom")
        require(len(row["phases"])==2 and all(c["exit_code"]==0 and not c["timed_out"] and not c["interrupted"] for c in row["phases"]),"Phase failed")
        require(row["source_sha256"]==sha(root/(m+".lean")),"Source mismatch")
        require(row["objects"][m+".olean"]["sha256"]==sha(root/(m+".olean")),"Object mismatch")
        imports.append("import "+m)
        known[i]="original_index_"+str(i)
    require(sorted(known)==sorted(data["verified_here"]+[0,5]),"Receipt coverage differs")
    keys=sorted(known)
    cases=", ".join(map(str,keys))
    proof=",\n    ".join(known[i] for i in keys)
    content="\n".join(imports)+f"""

namespace OMA.E107CompactProof
set_option maxHeartbeats 0
set_option maxRecDepth 131072
theorem {a.name} : ∀ k ∈ ([{cases}] : List Nat),
    E107ExactAccess.e107DispatchCase k := by
  simp only [List.forall_mem_cons]
  exact ⟨{proof},
    by simp⟩

#print axioms {a.name}
end OMA.E107CompactProof
"""
    with a.out.open("x") as f:f.write(content)
    print(json.dumps({"indices":keys,"n":len(keys),"sha256":sha(a.out),"snapshot_sha256":sha(a.snapshot)}))

if __name__=="__main__":main()
