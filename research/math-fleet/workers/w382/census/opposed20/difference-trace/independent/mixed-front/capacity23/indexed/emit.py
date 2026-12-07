"""Generate direct four-bit capacity pages and independently schedulable kernel proofs."""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
NS="FourTermInterval.MaskCapacity.Width23"

def module(build,name,imports,lines):
    body=[*("import "+i for i in imports),"",f"namespace {NS}","set_option maxRecDepth 131072","set_option maxHeartbeats 0",*lines,f"end {NS}",""]
    (build/(name+".lean")).write_text("\n".join(body),encoding="utf8",newline="\n")
    return name

def table(build):
    meta=json.loads((HERE/"receipt.json").read_bytes())
    chunks=[]
    for p in meta["parts"]:
        b=base64.b64decode((HERE/p["file"]).read_text().strip(),validate=True)
        assert len(b)==p["bytes"] and sha256(b).hexdigest()==p["sha256"]
        chunks.append(b)
    data=b"".join(chunks)
    assert len(data)==2**22 and sha256(data).hexdigest()==meta["sha256"]
    pages=[]
    for j in range(256):
        part=data[j*16384:(j+1)*16384]
        words=[int.from_bytes(part[i:i+32],"little") for i in range(0,len(part),32)]
        n=f"Numeric23Page{j:03}"
        pages.append(module(build,n,[],[f"def values{j:03} : Array Nat := #[",",".join(map(hex,words))+"]"]))
    name=module(build,"Numeric23Table",[*pages,"ExactWidth23","NumericWidth23Core"],[
        "private def numericBanks : Array (Array Nat) := #["+ ",".join(f"values{i:03}" for i in range(256))+"]",
        "def numericCap (m : Nat) : Nat :=",
        "  let packed := (numericBanks[(m >>> 15) % 256]!)[(m >>> 6) % 512]!",
        "  (packed >>> (4*(m%64))) % 16",
        "def numericCell := cell numericCap policy"])
    return [*pages,name]

def proofs(build,first,stop,size):
    assert 0<=first<stop<=2**23 and size>0
    pages=[]
    bounds=[]
    for lo in range(first,stop,size):
        hi=min(stop,lo+size)
        n=f"Numeric23Check{lo:07}_{hi:07}"
        th=f"numeric{lo}_{hi}"
        pages.append(module(build,n,["Numeric23Table"],[
            f"theorem {th} : ∀ m, {lo} ≤ m → m < {hi} → numericCell m = true :=",
            f"  FourTermInterval.MaskCapacity.checked_block (start := {lo}) (length := {hi-lo}) (by decide +kernel)"]))
        bounds.append((lo,hi,th))
    if first==0 and stop==2**23:
        joins=[]
        while len(bounds)>1:
            next_bounds=[]
            for i in range(0,len(bounds),2):
                if i+1==len(bounds):
                    next_bounds.append(bounds[i])
                else:
                    lo,mid,a=bounds[i]
                    middle,hi,b=bounds[i+1]
                    assert middle==mid
                    th=f"numericJoined{lo}_{hi}"
                    joins.append(f"private theorem {th} : ∀ m, {lo} ≤ m → m < {hi} → numericCell m = true := FourTermInterval.MaskCapacity.combine {a} {b}")
                    next_bounds.append((lo,hi,th))
            bounds=next_bounds
        joins += ["theorem numeric_upper : FourTermInterval.GroupedMask.Oracle 23 numericCap :=",
                  f"  numeric_oracle numericCap policy (fun m h => {bounds[0][2]} m (Nat.zero_le _) h)","#print axioms numeric_upper"]
        pages.append(module(build,"Numeric23Results",pages,joins))
    return pages
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("build",type=Path)
    p.add_argument("--first",type=int,default=0)
    p.add_argument("--stop",type=int,default=2**23)
    p.add_argument("--size",type=int,default=8192)
    args=p.parse_args()
    for name in [*table(args.build),*proofs(args.build,args.first,args.stop,args.size)]:
        print(name)
