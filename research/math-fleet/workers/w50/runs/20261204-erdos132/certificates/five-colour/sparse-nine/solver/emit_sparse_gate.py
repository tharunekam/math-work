"""Emit one kernel SAT gate from a sparse root and its explicit local obstructions."""
import gzip
import json
from pathlib import Path
import sys
from collections import Counter
from itertools import combinations
def balanced(op,pieces,identity):
    if not pieces:return identity
    if len(pieces)==1:return pieces[0]
    mid=len(pieces)//2
    return "("+balanced(op,pieces[:mid],identity)+op+balanced(op,pieces[mid:],identity)+")"
def main(data,out):
    bank=json.loads(gzip.decompress(data.read_bytes()))
    q=bank["q"];r=Counter(bank["root"]);cuts=bank["entries"]
    edges=list(combinations(range(9),2))
    open_e=[i for i,e in enumerate(edges) if e[1]>=6]
    idx={e:i for i,e in enumerate(open_e)}
    w=lambda k:f"(x.extractLsb' {3*k} 3)"
    all_ordinary=balanced(" && ",[f"decide ({w(k)} < (5 : BitVec 3))" for k in range(21)],"true")
    lines=["import SparseKernelLRAT","set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option maxRecDepth 100000","namespace Erdos132.SparseGate","open Erdos132.SparseKernelLRAT",f"def valid (x : BitVec 63) : Bool := {all_ordinary}"]
    for c in range(5):
        squares=[f"(if {w(k)} == ({c} : BitVec 3) then (1 : BitVec 6) else 0)" for k in range(21)]
        expression=balanced(" + ",[f"({r[c]} : BitVec 6)"]+squares,"0")
        lines.append(f"def freq{c} (x : BitVec 63) : BitVec 6 := {expression}")
    words=[]
    for row in cuts:
        mask=bits=0
        for e,c in row["cube"]:
            mask|=7<<(3*idx[e]);bits|=c<<(3*idx[e])
        words.append(f"((x &&& ({mask} : BitVec 63)) == ({bits} : BitVec 63))")
    lines.append("def someObstruction (x : BitVec 63) : Bool := "+balanced(" || ",words,"false"))
    lines.append("theorem excludes (x : BitVec 63) (validity : valid x = true)")
    for c in range(5):
        lo=1 if c in (q,4) else 10
        lines.append(f"    (mass{c} : ({lo} : BitVec 6) ≤ freq{c} x)")
    lines += ["    (sparse : freq4 x ≤ (3 : BitVec 6)) : someObstruction x = true := by",
              "  simp only [valid, freq0, freq1, freq2, freq3, freq4, someObstruction] at *",
              "  sparse_bv_kernel","end Erdos132.SparseGate","#print axioms Erdos132.SparseGate.excludes",""]
    out.write_text("\n".join(lines))
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
