"""Bind the physical certificate directly to the catalogue columns in ordinary Lean."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE, COMPILER, PIN, audit, kernel
from dense_fringes import dense

def render(width, case, out):
    words,_=dense(width)
    size=len(words)
    assert size==case["population"]
    arrays=[bytearray((size+7)//8) for _ in range(width)]
    for j,m in enumerate(words):
        while m:
            b=m&-m
            arrays[b.bit_length()-1][j//8]|=1<<(j%8)
            m^=b
    columns=[int.from_bytes(c,"little") for c in arrays]
    name=f"Fringe{width}Columns"
    rows=["("+str(m)+","+str(codes)+")" for m,codes in case["anchors"]]
    source=[
        "import FringeColumns","","namespace Erdos142Interval90.FringeColumns."+name,
        "open FourTermInterval Erdos142Interval90.CatalogueCNF",
        "set_option maxHeartbeats 0","set_option maxRecDepth 32768","",
        "def words : List Nat := "+str(words),"def columns : Array Nat := #"+str(columns),
        "def col (i : Nat) : Nat := columns[i]?.getD 0",
        "def table : List Row := [",",\n".join(rows)+"]","",
        f"private theorem order_ok : words = (List.range {size}).map (recovered {width} col) := by decide +kernel",
        f"private theorem left_ok : unions (leftColumns {width} (2^{size}-1) col) (table.map Prod.fst) = 2^{size}-1 := by decide +kernel",
        f"private theorem right_ok : table.all (checked {width} {size} col) = true := by decide +kernel","",
        f"theorem excludes {{s : Nat → Bool}} (free : Free s {45+width})",
        f"    (left : ∃ m ∈ words, Contains s {width} m)",
        f"    (right : ∃ m ∈ words, Contains (fun i => s (45+i)) {width} m) : False :=",
        "  table_excludes order_ok left_ok right_ok free left right",
        "#print axioms excludes","end Erdos142Interval90.FringeColumns."+name,""]
    (out/(name+".lean")).write_text("\n".join(source))
    return name

def main(prior,out,compile_all):
    out.mkdir(parents=True,exist_ok=True)
    doc=json.loads((HERE/"crossing-covers.json").read_bytes())
    names=[render(w,doc["cases"][str(w)],out) for w in (33,34,35)]
    if not compile_all:return
    version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
    assert COMPILER in version
    for nm in ("IntervalSearch","SpanBounds","Extrema","CatalogueCNF","FringeColumns"):
        if nm in BASE:
            rel,digest=BASE[nm];raw=(prior/rel).read_bytes()
            assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==digest
            (out/(nm+".lean")).write_bytes(raw)
        else:
            directory=HERE.parent/"lean" if nm=="CatalogueCNF" else HERE
            shutil.copyfile(directory/(nm+".lean"),out/(nm+".lean"))
        kernel(out,nm)
    for nm in names:kernel(out,nm)
    declarations=[("FringeColumns","Erdos142Interval90.FringeColumns.table_excludes")]
    declarations.extend((nm,"Erdos142Interval90.FringeColumns."+nm+".excludes") for nm in names)
    result=dict(worker=os.environ["GITHUB_SHA"],compiler=version,source_sha256={
                p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob("*.lean"))},
                axioms=audit(out,"AuditFringeColumns",declarations),exit_status=0)
    (out/"receipt.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":
    main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),len(sys.argv)==3)
