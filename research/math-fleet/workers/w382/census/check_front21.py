"""Certify which initial twelve-bit masks have a 21-point four-free completion on 45 sites."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"boundary"))
from masked_partition_project import fold, prepare
from forward_tables import render_tables

build,prior,exe=(Path(a).resolve() for a in sys.argv[1:4])
space="FourTermInterval.Population21Front"
stock,version,caps,small,_=prepare(build,prior,exe,"Population21Front",space)
manifest=json.loads((HERE/"population21-front12.json").read_bytes())
raw=(HERE/"population21-front12.tsv").read_bytes()
assert sha256(raw).hexdigest()==manifest["table_sha256"]
data=[tuple(map(int,line.split())) for line in raw.splitlines()]
assert [r[0] for r in data]==list(range(4096))
assert sum(r[1] for r in data)==8281508 and sum(r[1]>0 for r in data)==2118
assert sum(r[2] for r in data)==300061102

def emit(name,deps,lines):
    text=["import "+d for d in deps]+["","namespace "+space+".Checked",
          "open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema",
          "open FourTermInterval.AvailabilityCatalogue FourTermInterval.Population21Front",
          "set_option maxRecDepth 65536","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(text+lines+["end "+space+".Checked",""]),
                                     encoding="utf-8",newline="\n")
    stock.kernel(build,name)

base="PhysicalFront21Data"
emit(base,["Population21Front","ForwardCap44","MaskCapacity20Complete"],[
    *render_tables(45,caps),
    "abbrev cap20 := FourTermInterval.MaskCapacity.Table20.cap",
    "def score (j n b : Nat) : Nat := min (fastCap n)",
    "  (min (tileScore cap20 false j n b) (tileScore cap20 true j n b))",
    "theorem score_valid : ValidScore 45 score := by",
    "  have basic : ValidScore 45 (fun _ n _ => fastCap n) := by",
    "    simpa only [fastCap_eq] using (capacity_valid (width := 45) ForwardCap44.all)",
    "  have oracle := FourTermInterval.MaskCapacity.Table20.upper",
    "  exact min_valid basic (min_valid (tileScore_valid oracle false) (tileScore_valid oracle true))",
    "theorem absent (key need banned : Nat) (small : key < 4096)",
    "    (balance : count key.testBit 0 12 + need = 21)",
    "    (blocked : PrefixCatalogue.bans rows key 12 = banned)",
    "    (closed : AvailabilityCatalogue.classify score (fun _ => false) rows 33 12 key banned key need = true) :",
    "    ¬Reachable key := by",
    "  rintro ⟨s,free,size,origin⟩",
    "  have found : (fun _ : Nat => false) (mask s 0 45) = true := by",
    "    apply AvailabilityCatalogue.accept_prefix (needed := need) (remaining := 33)",
    "      (accept := fun _ => false) score_valid rows (by decide) small balance ?_ free origin size",
    "    rw [blocked]", "    exact closed",
    "  exact Bool.noConfusion found"])

def first_bans(key):
    banned=0
    for third in range(12):
        for step in range(1,third//2+1):
            required=sum(1<<(third-i*step) for i in range(3))
            if key&required==required:
                banned|=1<<(third+step)
    return banned

def page(section):
    first=32*section
    lines=[]
    for key,profiles,nodes,word,obstruction in data[first:first+32]:
        label=f"v{key:04}"
        if word:
            assert profiles>0 and word.bit_count()==21 and word%4096==key
            assert all(not (word & (word>>d) & (word>>(2*d)) & (word>>(3*d))) for d in range(1,15))
            decision=(f"Decisions.yes {key} (witness (word := {word}) "
                      "(by decide +kernel) (by decide +kernel) (by decide +kernel))")
        elif obstruction>=0:
            step,start=divmod(obstruction,12)
            assert profiles==nodes==0 and step>0 and start+3*step<12
            assert all(key&(1<<(start+i*step)) for i in range(4))
            decision=(f"Decisions.no {key} (obstructed (a := {start}) (d := {step}) "
                      "(by decide) (by decide) (by decide +kernel))")
        else:
            assert profiles==0 and nodes>0
            decision=(f"Decisions.no {key} (absent {key} {21-key.bit_count()} {first_bans(key)} "
                      "(by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))")
        lines += [f"private def {label} : Decisions {key} {key+1} :=", "  "+decision]
    name=f"PhysicalFront21Page{section:03}"
    lines += [f"def page{section:03} : Decisions {first} {first+32} :=",
              "  "+fold([f"v{k:04}" for k in range(first,first+32)],lambda a,b:f"(Decisions.join {a} {b})")]
    emit(name,[base],lines)
    return name

with ThreadPoolExecutor(max_workers=2) as pool:
    pages=list(pool.map(page,range(128)))
root="PhysicalFront21Complete"
emit(root,pages,["def answers : Decisions 0 4096 :=",
    "  "+fold([f"page{i:03}" for i in range(128)],lambda a,b:f"(Decisions.join {a} {b})"),
    "def possible := (List.range 4096).filter answers.lookup",
    "theorem number : possible.length = 2118 := by decide +kernel",
    "theorem exact_initial (k : Nat) : k ∈ possible ↔ Reachable k := by",
    "  constructor", "  · intro member",
    "    have both := List.mem_filter.mp member",
    "    exact (answers.correct k (Nat.zero_le _) (List.mem_range.mp both.1)).mpr both.2",
    "  · intro reachable", "    have small : k < 4096 := by",
    "      obtain ⟨s,_,_,origin⟩ := reachable", "      rw [←origin]",
    "      exact Erdos142Interval90.TruthColumns.mask_bounded s 0 12",
    "    exact List.mem_filter.mpr ⟨List.mem_range.mpr small, (answers.correct k (Nat.zero_le _) small).mp reachable⟩"])
audits=stock.audit(build,"AuditFront21",[(root,space+".Checked."+s) for s in ("number","exact_initial")]
    +[(base,space+".Checked.score_valid"),("AvailabilityPrefix","FourTermInterval.AvailabilityCatalogue.accept_prefix")])
receipt=dict(run=os.environ["GITHUB_RUN_ID"],worker=os.environ["GITHUB_SHA"],compiler=version,
    checker=sys.argv,depth=12,width=45,population=21,keys=4096,reachable=2118,impossible=1978,
    locally_obstructed=1863,zero_completions_by_search=115,ground_search_states=271511,
    physical_words_used_as_positive_witnesses=2118,table_sha256=manifest["table_sha256"],
    ordinary_kernel_all_45bit_words_classified=False,axioms=audits,exit_status=0)
(build/"physical-front21-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
