"""Prove the three-site boundary obstruction against the entire original right census.

At 128 words per bit-column table, ordinary Lean checks the encoding of every
physical word and the row reduction against all 265,779 words. The exported
obstruction only assumes membership in this census. Its completeness theorem
can be composed independently.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import sys

HERE=Path(__file__).resolve().parent
CENSUS=HERE.parent/"census"
sys.path.insert(0,str(CENSUS))
from native_project import configure
from forward_tables import lookup

SPACE="Erdos142Interval90.CrossingMatrix.ThreeSites"
MASK=7*2**42
PAGE=128
GROUP=8


def balanced(items,join):
    if len(items)==1:
        return items[0]
    middle=len(items)//2
    return join(balanced(items[:middle],join),balanced(items[middle:],join))


def run(build,prior,exe):
    stock,version,restore=configure(build,prior,exe)
    for stem,d in [("TruthColumns",HERE.parent/"lean"),("TruthSelections",HERE.parent/"lean"),
                   ("CrossingMatrix",HERE),("CrossingEncoding",HERE)]:
        shutil.copyfile(d/(stem+".lean"),build/(stem+".lean"))
    restore("CrossingEncoding")
    def kernel(name,deps,lines):
        source=["import "+d for d in deps]+["", "namespace "+SPACE,
            "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CrossingMatrix",
            "set_option maxRecDepth 131072","set_option maxHeartbeats 0",""]+lines+["","end "+SPACE,""]
        (build/(name+".lean")).write_text("\n".join(source),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    raw=(CENSUS/"population22.u64le").read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    assert digest=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0"
    words=[w for w, in struct.iter_unpack("<Q",raw)]
    assert len(words)==265779 and words==sorted(set(words))
    rows=[]
    for d in range(1,30):
        for a in range(45):
            pts=[a+j*d for j in range(4)]
            if 45<=pts[-1]<90 and all(MASK & 2**j for j in pts if j<45):
                rows.append((a,d))
    case=json.loads((HERE/"matrix/three-sites.json").read_bytes())
    q,r=case["lower_witness"]
    witness=MASK+(q<<45)+(r<<67)
    assert (q.bit_count()+r.bit_count())==21
    assert not any(witness&(witness>>d)&(witness>>(2*d))&(witness>>(3*d)) for d in range(1,30))
    base=kernel("MatrixThreeBase",["CrossingEncoding"],[
        "def rows : List Row := ["+", ".join(f"⟨{a},{d},by decide,by decide⟩" for a,d in rows)+"]",
        "def Rejects (ws : List Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →",
        "  s 42 = true → s 43 = true → s 44 = true → mask s 45 45 ∈ ws → False",
        "theorem combine {a b : List Nat} (lo : Rejects a) (hi : Rejects b) : Rejects (a++b) := by",
        "  intro s free h0 h1 h2 member",
        "  rcases List.mem_append.mp member with left | right",
        "  · exact lo s free h0 h1 h2 left", "  · exact hi s free h0 h1 h2 right",
        f"private theorem retained {{s : Nat → Bool}} (p : s 42 = true) (q : s 43 = true) (r : s 44 = true) :",
        f"    ∀ i < 45, (Nat.testBit {MASK}) i = true → s i = true := by",
        f"  have table : (List.range 45).all (fun i => !((Nat.testBit {MASK}) i) || decide (i=42 ∨ i=43 ∨ i=44)) = true := by decide +kernel",
        "  intro i inside on", "  have h := List.all_eq_true.mp table i (List.mem_range.mpr inside)",
        "  simp [on] at h","  rcases h with h | h | h","  · simpa only [h] using p",
        "  · simpa only [h] using q","  · simpa only [h] using r",
        f"theorem rejectsPage {{e : Encoding}} {{ws : List Nat}} (layout : e.verify 0 ws = true)",
        f"    (clear : filter e.domain e.column {MASK} e.domain rows = 0) : Rejects ws := by",
        "  intro s free p q r member", "  exact excluded free e.domain e.column",
        f"    (Encoding.represents (e.of_verified ws 0 layout member)) {MASK} (retained p q r) rows clear",
        "def noRow (word a d : Nat) := !(decide (0<d ∧ a+3*d<90) &&",
        "  word.testBit a && word.testBit (a+d) && word.testBit (a+2*d) && word.testBit (a+3*d))",
        f"private theorem witnessTable : (List.range 90).all (fun a => (List.range 90).all (noRow {witness} a)) = true := by decide +kernel",
        f"theorem attaining : ∃ s : Nat → Bool, Free s 90 ∧ s 42 = true ∧ s 43 = true ∧ s 44 = true ∧ count s 45 45 = 21 := by",
        f"  refine ⟨Nat.testBit {witness}, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩",
        "  intro a d pos room p0 p1 p2 p3",
        "  have tested := List.all_eq_true.mp (List.all_eq_true.mp witnessTable a (List.mem_range.mpr (by omega))) d (List.mem_range.mpr (by omega))",
        "  simp [noRow, pos, room, p0, p1, p2, p3] at tested"])
    def subset(index):
        chunk=words[index*PAGE:(index+1)*PAGE]
        k=len(chunk)
        cols=[sum(((w>>j)&1)<<i for i,w in enumerate(chunk)) for j in range(45)]
        return [f"def words{index} : List Nat := "+str(chunk),
                f"def enc{index} : Encoding := ⟨{k},{hex(2**k-1)},fun j => "+lookup("j",[hex(c) for c in cols])+"⟩",
                f"theorem checked{index} : Rejects words{index} := rejectsPage (e := enc{index}) "
                "(by decide +kernel) (by decide +kernel)"]
    count=(len(words)+PAGE-1)//PAGE
    def group(start):
        ids=range(start,min(start+GROUP,count))
        lines=sum((subset(i) for i in ids),[])
        group_name=f"MatrixThreeGroup{start//GROUP}"
        join_lists=lambda x,y:f"({x} ++ {y})"
        join_terms=lambda x,y:f"(combine {x} {y})"
        lines += [f"def list{start//GROUP} : List Nat := "+balanced([f"words{i}" for i in ids],join_lists),
            f"theorem reject{start//GROUP} : Rejects list{start//GROUP} := "+balanced([f"checked{i}" for i in ids],join_terms)]
        return kernel(group_name,[base],lines)
    with ThreadPoolExecutor(max_workers=2) as pool:
        parts=list(pool.map(group,range(0,count,GROUP)))
    join_lists=lambda x,y:f"({x} ++ {y})"
    join_terms=lambda x,y:f"(combine {x} {y})"
    root=kernel("MatrixThreeComplete",parts,[
        "def originalWords : List Nat := "+balanced([f"list{i}" for i in range(len(parts))],join_lists),
        "theorem original : Rejects originalWords := "+balanced([f"reject{i}" for i in range(len(parts))],join_terms)])
    names=[(base,SPACE+".attaining"),(root,SPACE+".original"),
           ("CrossingMatrix","Erdos142Interval90.CrossingMatrix.excluded"),
           ("CrossingEncoding","Erdos142Interval90.CrossingMatrix.Encoding.of_verified")]
    audit=stock.audit(build,"AuditThreeSites",names)
    receipt=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
        words=len(words),catalogue_sha256=digest,physical_crossing_rows=len(rows),pages=count,
        lower_witness=witness,axioms=audit,exit_status=0)
    (build/"matrix-three-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)


if __name__=="__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:4]))
