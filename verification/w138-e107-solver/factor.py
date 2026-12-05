"""Factor repeated kernel-check declarations while preserving all ranges and dependencies."""
import json,re,sys
from pathlib import Path
from hashlib import sha256
def compact(text):
    # Sections are accepted by Lean's standard namespace scoping.
    nhelper="""set_option maxRecDepth 100000
set_option maxHeartbeats 0
def checkNums (a n : Nat) (h : rangeOK a n = true) : PLift (Slice a (a+n)) := ⟨sliceOfCheck h⟩
"""
    ng=0
    def subnum(m):
        nonlocal ng
        pre=nhelper if ng==0 else ''
        ng+=1
        return pre+f"def {m[1]} := checkNums {m[2]} {m[4]} (by decide +kernel)"
    text=re.sub(r"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef (\w+) : PLift \(Slice (\d+) (\d+)\) := ⟨sliceOfCheck \(n := (\d+)\) \(by decide \+kernel\)⟩",subnum,text)
    shelper="""set_option maxRecDepth 100000
set_option maxHeartbeats 0
def checkRows (a n : Nat) (h : ((List.range n).all fun k => sourceOK (a+k)) = true) : PLift (SourceSlice a (a+n)) := ⟨sourceChecked h⟩
"""
    ns=0
    def subbase(m):
        nonlocal ns
        pre=shelper if ns==0 else ''
        ns+=1
        return pre+f"def {m[1]} := checkRows {m[2]} {m[4]} (by decide +kernel)"
    text=re.sub(r"set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef (\w+) : PLift \(SourceSlice (\d+) (\d+)\) := ⟨sourceChecked \(n := (\d+)\) \(by decide \+kernel\)⟩",subbase,text)
    assert ng and ns,(ng,ns)
    mapnames=dict()
    def alias(m):
        if m[0] not in mapnames:mapnames[m[0]]='j'+str(len(mapnames))
        return mapnames[m[0]]
    return re.sub(r'\b(?:span|src)\d+to\d+\b',alias,text)
if __name__=='__main__':
    orig,out=map(Path,sys.argv[1:]);data=compact(orig.read_text()).encode();out.write_bytes(data)
    print(len(data),sha256(data).hexdigest(),flush=True)
