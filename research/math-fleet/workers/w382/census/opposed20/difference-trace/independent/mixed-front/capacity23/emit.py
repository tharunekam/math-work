"""Generate a direct constant-time lookup for the verified omission policy."""
import base64
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
NS="FourTermInterval.MaskCapacity.Width23"

def generate(build):
    receipt=json.loads((HERE/"receipt.json").read_bytes())
    raw=base64.b64decode((HERE/"policy.b64").read_text().strip(),validate=True)
    assert len(raw)==receipt["bytes"] and sha256(raw).hexdigest()==receipt["sha256"]
    words=[0]*(1<<17)
    x=cursor=seen=0
    while cursor<len(raw):
        step=shift=0
        while True:
            b=raw[cursor]
            cursor+=1
            step+=(b&127)<<shift
            if b<128:
                break
            shift+=7
        x+=step
        digit=raw[cursor]
        cursor+=1
        assert step>0 and x<1<<23 and 1<=digit<=77
        words[x>>6]|=digit<<(7*(x%64))
        seen+=1
    assert seen==617200
    pages=[]
    for j in range(256):
        group=words[j*512:j*512+512]
        name=f"Cap23Page{j:03}"
        pages.append(name)
        content=["",f"namespace {NS}","set_option maxRecDepth 131072",
                 f"def bank{j:03} : Array Nat := #[",",".join(hex(x) for x in group)+"]",
                 f"end {NS}",""]
        (build/(name+".lean")).write_text("\n".join(content),encoding="utf8",newline="\n")
    lines=["import Width23Core",*("import "+n for n in pages),"",f"namespace {NS}",
           "private def banks : Array (Array Nat) := #["+ ",".join(f"bank{i:03}" for i in range(256))+"]",
           "private def rows : Array Row := #["+ ",".join(f"({a},{d})" for d in range(1,8) for a in range(23-3*d))+"]",
           "def policy (m : Nat) : Option Row :=",
           "  let data := (banks[(m >>> 15) % 256]!)[(m >>> 6) % 512]!",
           "  let digit := (data >>> (7*(m%64))) % 128",
           "  if digit = 0 then none else rows[digit-1]?",
           "def cap := value policy 4",
           "theorem upper : FourTermInterval.GroupedMask.Oracle 23 cap := oracle policy",
           "#print axioms upper",f"end {NS}",""]
    (build/"ExactWidth23.lean").write_text("\n".join(lines),encoding="utf8",newline="\n")
    hard=receipt["rounds"][2]["hard"]
    assert len(hard)==9
    checks=["import ExactWidth23","",f"namespace {NS}","set_option maxRecDepth 131072","set_option maxHeartbeats 0"]
    for x,v,_ in hard:
        checks.append(f"theorem hard{x} : cap {x} = {v} := by decide +kernel")
    checks.extend([f"end {NS}",""])
    (build/"ExactWidth23Hard.lean").write_text("\n".join(checks),encoding="utf8",newline="\n")
    return [*pages,"ExactWidth23","ExactWidth23Hard"]
if __name__=="__main__":
    for name in generate(Path(sys.argv[1]).resolve()):
        print(name)
