"""Generate literal-order ZDD tables and independently checkable stock prefix batches."""
import argparse
from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
NS="FourTermInterval.LeftZdd"

def module(build,name,imports,lines):
    content=[*("import "+m for m in imports),"",f"namespace {NS}","set_option maxRecDepth 131072",
             "set_option maxHeartbeats 0",*lines,"",f"end {NS}",""]
    (build/(name+".lean")).write_text("\n".join(content),encoding="utf8",newline="\n")
    return name

def data_modules(build):
    meta=json.loads((HERE/"manifest.json").read_bytes())
    chunks=[]
    for p in meta["parts"]:
        b=(HERE/p["file"]).read_bytes()
        assert len(b)==p["bytes"] and sha256(b).hexdigest()==p["sha256"]
        chunks.append(b)
    data=b"".join(chunks)
    pages=[]
    buf=[0,0]
    def flush():
        n=len(pages)
        pages.append(module(build,f"LeftZddData{n:03}",[],
            [f"def page{n:03} : Array Nat := #[",",".join(map(hex,buf))+"]"]))
        buf.clear()
    for layer in meta["levels"]:
        b=data[layer["offset"]:layer["offset"]+layer["bytes"]]
        assert sha256(b).hexdigest()==layer["sha256"]
        at=0
        def nat():
            nonlocal at
            z=shift=0
            while True:
                v=b[at]
                at+=1
                z+=(v&127)<<shift
                if v<128:
                    return z
                shift+=7
                assert shift<28
        for _ in range(layer["nodes"]):
            low=nat()
            high=nat()
            assert max(low,high)<2**21 and high>0
            buf.append((layer["bit"]<<42)|(low<<21)|high)
            if len(buf)==4096:
                flush()
        assert at==len(b)
    if buf:
        flush()
    main=module(build,"LeftZddTable",pages,["private def pages : Array (Array Nat) := #["+ ",".join(f"page{i:03}" for i in range(len(pages)))+"]",
        "def entry (id : Nat) : Nat := (pages[id >>> 12]!)[id % 4096]!",
        "def walk : Nat → Nat → Nat → Bool",
        "  | 0,id,x => decide (id=1 ∧ x=0)",
        "  | fuel+1,id,x => if id < 2 then decide (id=1 ∧ x=0) else",
        "      let row := entry id",
        "      let bit := 2^(row >>> 42)",
        "      if 2*bit ≤ x then false else if bit ≤ x then walk fuel (row % 2^21) (x-bit)",
        "      else walk fuel ((row >>> 21) % 2^21) x",
        f"def member (x : Nat) := walk 45 {meta['root']} x"])
    return [*pages,main]

def geometric_modules(build):
    aps=[(a,d) for d in range(1,15) for a in range(45-3*d)]
    def rules(indices):
        return "["+",".join(f"(.forward 45 {a} {d} (by decide) (by decide))" for a,d in indices)+"]"
    lines=["open FourTermInterval.MaskCapacity.Width23","open FourTermInterval.ForwardCapped (Rule)",
           "def geometricRows : List (Nat × Nat) := ["+",".join(f"({a},{d})" for a,d in aps if a+3*d<22)+"]",
           "def seedRules : List (Rule 45) := "+rules((a,d) for a,d in aps if a+2*d<22<=a+3*d),
           "def choices : Nat → List (Rule 45)"]
    lines += [f"  | {i} => "+rules((a,d) for a,d in aps if a+2*d==i) for i in range(22,45)]
    lines += ["  | _ => []","def baseCap (m : Nat) := baseValue m partitions",
              "theorem base_upper : GroupedMask.Oracle 23 baseCap := fun m _ => base_local m partitions",
              "def test := prefixTest baseCap member geometricRows seedRules choices",
              "theorem covered (all : ∀ p, p<2^22 → test p=true) {s : Nat → Bool} (free : Free s 45) (weight : count s 0 45 = 21) : member (Extrema.mask s 0 45) = true :=",
              "  all_prefixes base_upper member geometricRows seedRules choices all free weight",
              "#print axioms covered"]
    return [module(build,"LeftZddCases",["PrefixCoverage","Width23Core","LeftZddTable"],lines)]

def checked_pages(build,first,stop,size,join=False):
    assert 0<=first<stop<=2**22 and size>0
    names=[]
    bounds=[]
    for lo in range(first,stop,size):
        hi=min(lo+size,stop)
        name=f"LeftZddRange{lo:07}_{hi:07}"
        th=f"range{lo}_{hi}"
        names.append(module(build,name,["LeftZddCases"],[
            f"theorem {th} : ∀ p, {lo} ≤ p → p < {hi} → test p = true :=",
            f"  MaskCapacity.checked_block (start := {lo}) (length := {hi-lo}) (by decide +kernel)"]))
        bounds.append((lo,hi,th))
    if join:
        assert first==0 and stop==2**22
        lines=[]
        while len(bounds)>1:
            merged=[]
            for i in range(0,len(bounds),2):
                if i+1==len(bounds):
                    merged.append(bounds[i])
                    continue
                lo,mid,x=bounds[i]
                shared,hi,y=bounds[i+1]
                assert shared==mid
                th=f"merged{lo}_{hi}"
                lines.append(f"private theorem {th} : ∀ p, {lo} ≤ p → p < {hi} → test p = true := MaskCapacity.combine {x} {y}")
                merged.append((lo,hi,th))
            bounds=merged
        lines+=["theorem all_physical_left {s : Nat → Bool} (free : Free s 45) (size : count s 0 45 = 21) : member (Extrema.mask s 0 45) = true :=",
                f"  covered (fun p h => {bounds[0][2]} p (Nat.zero_le _) h) free size",
                "#print axioms all_physical_left"]
        names.append(module(build,"LeftZddComplete",names,lines))
    return names

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path)
    parser.add_argument("--first",type=int,default=439)
    parser.add_argument("--stop",type=int,default=440)
    parser.add_argument("--page-size",type=int,default=1024)
    parser.add_argument("--full",action="store_true")
    args=parser.parse_args()
    first,stop=(0,2**22) if args.full else (args.first,args.stop)
    for m in [*data_modules(args.build),*geometric_modules(args.build),*checked_pages(args.build,first,stop,args.page_size,args.full)]:
        print(m)
