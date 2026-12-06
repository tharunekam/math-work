"""Emit immutable sparse-nine location witnesses as ordinary kernel-reduced Lean declarations."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
def pack(digits, base):
    return sum(int(c)*base**i for i,c in enumerate(digits))
def main(archive, work, first, last):
    data=gzip.decompress(bytes.fromhex(archive.read_text()))
    assert hashlib.sha256(data).hexdigest()=="ba20b19afb6913825fb1788274454eae7612f3f3a30a3f49e9ed2396d8676a04"
    rows=list(map(json.loads,data.splitlines()))
    assert len(rows)==4176
    bins=[rows[i:i+32] for i in range(0,len(rows),32)]
    for page in range(first,min(last,len(bins))):
        s=["module","public import SparseNineTerminalCore","public section","namespace Erdos132.SparseNineTerminals",f"namespace Page{page}","set_option maxRecDepth 100000","set_option maxHeartbeats 0","@[expose] def rows : List Row := ["]
        q=[]
        for z in bins[page]:
            e=z["exclusion"]
            cols=0;kind=0
            if e["case"]=="level5":
                kind={89:1,133:2}[e["primary_index"]]
                cols=pack([e["colours"][str(i)] for i in range(4)],8)
            else:
                assert e["case"]=="two-circles"
            q.append(f"  ⟨{pack(z['word'],5)}, {kind}, {pack(e['sites'],16)}, {cols}⟩")
        s.extend([",\n".join(q)+"]","theorem checked : check rows = true := by decide +kernel","theorem all_obstructed (r : Row) (h : r ∈ rows) : Witness r := witness_mem checked r h",f"end Page{page}","end Erdos132.SparseNineTerminals",f"#print axioms Erdos132.SparseNineTerminals.Page{page}.all_obstructed",""])
        (work/f"SparseTerminalPage{page}.lean").write_text("\n".join(s))
    return min(len(bins),last)
if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
