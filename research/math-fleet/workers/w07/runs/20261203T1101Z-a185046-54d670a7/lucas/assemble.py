from pathlib import Path
from sys import argv
here=Path(__file__).resolve().parent
get=lambda x:(here/(x+".part")).read_text()
def scan_proofs(f,count,chunk,glob):
    blocks=[];parts=[]
    for i in range(0,count,chunk):
        n=min(chunk,count-i);name=f"{f}_at_{i}"
        parts.append(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\nprivate theorem {name} : scan {f} {i} {n} = true := by decide +kernel\n")
        blocks.append((i,n,name))
    def join(b):
        if len(b)==1:return b[0]
        k=len(b)//2
        s,n,l=join(b[:k]);t,m,r=join(b[k:])
        assert s+n==t
        return s,n+m,f"(scan_join (s := {s}) (a := {n}) (b := {m}) {l} {r})"
    src=join(blocks)[2];parts.append(f"private theorem {glob} : scan {f} 0 {count} = true :=\n  {src}\n")
    return "\n".join(parts)
src0="import Mathlib\n\n"
std=get("Prelude")+get("Values")+get("Rows")+get("RowsCore")+get("Exceptions")+get("Mask")+get("Extraction")
base=(src0+std)
# Pilots use real rows near the maximum-sized entries too.
pilot=base+"""
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
example : scan rowOK 0 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
example : scan rowOK 168 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
example : scan rowOK 7557 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
example : blockOK 38 = true := by decide +kernel

end A185Tail
"""
(here/"Pilot.lean").write_text(pilot)
(here/"Generic.lean").write_text(src0+get("Prelude")+"end A185Tail\n")
full=std+scan_proofs("rowOK",7565,128,"rows_pass")+scan_proofs("blockOK",39,1,"blocks_pass")+get("End")
(here/"Sparse.part").write_text(full)
(here/"Sparse.lean").write_text(src0+full)
print("source",len(full.encode()))
