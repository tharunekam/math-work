"""Certify the dense half populations, their complete catalogues and their 90-site upper bounds."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"boundary"))
from masked_partition_project import fold, prepare
from dense_prefix_forest import lean_forest, prefix_forest
from forward_tables import render_tables

build, prior, exe = (Path(a).resolve() for a in sys.argv[1:4])
population=int(sys.argv[4])
assert population in (23,24)
space=f"Erdos142Interval90.DensePopulation.P{population}"
stock,version,caps,small,_=prepare(build,prior,exe,"DensePopulation",space)
manifest=json.loads((HERE/"dense-populations.json").read_bytes())["populations"][str(population)]
data=(HERE/f"dense{population}.tsv").read_bytes()
assert sha256(data).hexdigest()==manifest["words_tsv_sha256"]
audit_input=[tuple(map(int,line.split())) for line in data.splitlines()]
values=[w for w,_ in audit_input]
assert values==sorted(set(values)) and len(values)==manifest["count"]
assert all(w.bit_count()==population and w<2**45 for w in values)
words_at=defaultdict(list)
for word in values:
    words_at[word%4096].append(word)
assert len(words_at)==manifest["nonempty_initial_keys"]

def emit(name,imports,lines):
    head=["import "+d for d in imports]+["","namespace "+space,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
        "set_option maxRecDepth 131072","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(head+lines+["end "+space,""]),
                                     encoding="utf-8",newline="\n")
    stock.kernel(build,name)

stem=f"DensePhysical{population}"
base=stem+"Data"
right=render_tables(90,list(range(90)))
right=right[:next(i for i,line in enumerate(right) if line.startswith("def fastCap "))]
emit(base,["DensePopulation","ForwardCap44","MaskCapacity20Complete"],[
    "namespace Front",*render_tables(45,caps),"end Front","namespace Back",*right,"end Back",
    "abbrev cap20 := FourTermInterval.MaskCapacity.Table20.cap",
    "def shortScore (j n m : Nat) : Nat := min (Front.fastCap n)",
    "  (min (tileScore cap20 false j n m) (tileScore cap20 true j n m))",
    "def backScore (j n m : Nat) : Nat := min (Front.fastCap n)",
    "  (min (longScore cap20 false j n m) (longScore cap20 true j n m))",
    "private theorem ordinary {width : Nat} : ValidScore width (fun _ n _ => Front.fastCap n) := by",
    "  simpa only [Front.fastCap_eq] using (capacity_valid (width := width) ForwardCap44.all)",
    "theorem short_valid : ValidScore 45 shortScore := by",
    "  have o := FourTermInterval.MaskCapacity.Table20.upper",
    "  exact min_valid ordinary (min_valid (tileScore_valid o false) (tileScore_valid o true))",
    "theorem back_valid : ValidScore 90 backScore := by",
    "  have o := FourTermInterval.MaskCapacity.Table20.upper",
    "  exact min_valid ordinary (min_valid (longScore_valid o false) (longScore_valid o true))"])

def assemble_page(section):
    lo=section*32
    lines=[]
    searched=0
    for key in range(lo,lo+32):
        tag=f"{key:04}"
        ws=f"words{tag}"
        cov=f"cover{tag}"
        safe=f"safe{tag}"
        entries=words_at.get(key,[])
        chunks=[entries[i:i+8] for i in range(0,len(entries),8)] or [[]]
        names=[]
        proofs=[]
        for i,chunk in enumerate(chunks):
            label=f"list{tag}x{i:02}"
            names.append(label)
            proofs.append(label+"safe")
            lines.extend([f"private def {label} : List Nat := {chunk}",
                f"private theorem {label}safe : Safe {population} {label} :=",
                f"  safe_checked (by decide) back_valid Back.rows (by decide +kernel)"])
        lines += [f"def {ws} : List Nat := "+fold(names,lambda a,b:f"({a} ++ {b})"),
            f"theorem {safe} : Safe {population} {ws} := "+fold(proofs,lambda a,b:f"(safe_append {a} {b})")]
        statement=f"RangedCatalogue.Cover 45 12 {population} {key} {key+1} {ws}"
        obstruction=next(((a,d) for d in range(1,4) for a in range(12-3*d)
                          if all(key&(1<<(a+h*d)) for h in range(4))),None)
        if obstruction:
            assert not entries
            a,d=obstruction
            lines += [f"theorem {cov} : {statement} :=",
                f"  RangedCatalogue.obstructed (a := {a}) (d := {d}) (by decide) (by decide) (by decide) (by decide +kernel)"]
        else:
            state,tree,visited=prefix_forest(population,key,entries,small,caps)
            searched+=visited
            root=lean_forest(state,tree,f"{ws}.contains",tag,lines)
            lines += [f"theorem {cov} : {statement} :=",
                f"  cover_key (needed := {state[3]}) (blocked := {state[2]}) short_valid Front.rows",
                f"    (by decide) (by decide +kernel) (by decide +kernel) {root}"]
    tag=f"{section:03}"
    keys=range(lo,lo+32)
    lines.extend([f"def page{tag} := "+fold([f"words{k:04}" for k in keys],lambda a,b:f"({a} ++ {b})"),
        f"theorem covers{tag} : RangedCatalogue.Cover 45 12 {population} {lo} {lo+32} page{tag} :=",
        "  "+fold([f"cover{k:04}" for k in keys],lambda a,b:f"(RangedCatalogue.append {a} {b})"),
        f"theorem safePage{tag} : Safe {population} page{tag} :=",
        "  "+fold([f"safe{k:04}" for k in keys],lambda a,b:f"(safe_append {a} {b})")])
    name=stem+"Page"+tag
    emit(name,[base],lines)
    print(json.dumps({"page":section,"population":population,"front_nodes":searched}),flush=True)
    return name,searched

with ThreadPoolExecutor(max_workers=2) as pool:
    pages=list(pool.map(assemble_page,range(128)))
assert sum(n for _,n in pages)==manifest["front_nodes"]
root=stem+"Complete"
keys=[f"{i:03}" for i in range(128)]
emit(root,[m for m,_ in pages],[
    "def words : List Nat := "+fold(["page"+k for k in keys],lambda a,b:f"({a} ++ {b})"),
    f"theorem cover : RangedCatalogue.Cover 45 12 {population} 0 4096 words :=",
    "  "+fold(["covers"+k for k in keys],lambda a,b:f"(RangedCatalogue.append {a} {b})"),
    f"theorem safe : Safe {population} words :=",
    "  "+fold(["safePage"+k for k in keys],lambda a,b:f"(safe_append {a} {b})"),
    f"theorem cardinality : words.length = {len(values)} := by decide +kernel",
    "theorem distinct : words.Nodup := by decide +kernel",
    "theorem all_valid : words.all (fun w => PackedFree.check 45 w &&",
    f"    decide (count w.testBit 0 45 = {population} ∧ mask w.testBit 0 45 = w)) = true := by decide +kernel",
    "theorem exact_word (w : Nat) : w ∈ words ↔ ∃ s : Nat → Bool,",
    f"    Free s 45 ∧ count s 0 45 = {population} ∧ mask s 0 45 = w := by",
    "  constructor","  · intro h","    have facts := List.all_eq_true.mp all_valid w h",
    "    simp only [Bool.and_eq_true, decide_eq_true_eq] at facts",
    "    exact ⟨w.testBit,PackedFree.sound _ _ facts.1,facts.2⟩",
    "  · rintro ⟨s,free,size,origin⟩","    rw [←origin]",
    "    exact RangedCatalogue.complete cover s free size",
    f"theorem upper {{s : Nat → Bool}} (free : Free s 90) (size : count s 0 45 = {population}) :",
    "    count s 0 90 ≤ 40 := DensePopulation.full cover safe free size"])
exports=stock.audit(build,"Audit"+stem,[(root,space+"."+d) for d in
    ("cover","cardinality","distinct","all_valid","exact_word","upper")])
receipt=dict(compiler=version,worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],
    command=sys.argv,population=population,**manifest,axioms=exports,exit_status=0)
(build/f"dense-{population}-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
