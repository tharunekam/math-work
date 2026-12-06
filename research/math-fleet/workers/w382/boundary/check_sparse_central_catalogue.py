"""Build the complete 1,303-word catalogue using two independently checked dense tails."""
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent/"census"
sys.path.insert(0,str(CENSUS))
from accepted_capacities import restore_capacities
from native_project import configure
from forward_tables import render_tables
from ranged_catalogue import check_prefix

build, prior, executable = (Path(arg).resolve() for arg in sys.argv[1:4])
stock, compiler, restore = configure(build,prior,executable)
caps = restore_capacities(build,compiler)["capacities"]
for folder, module in [("lean","TruthColumns"),("lean","TruthSelections"),
                       ("boundary","PackedFree"),("near45","PackedWindow"),("boundary","SparseCentral")]:
    shutil.copyfile(HERE.parent/folder/(module+".lean"),build/(module+".lean"))
restore("SparseCentral")
scope = "Erdos142Interval90.SparseCentral.Original"
data = json.loads((HERE/"matrix/sparse-central-tails.json").read_bytes())
families = {k:[r for r in data if r["k"]==k] for k in (18,19)}

def compile_source(name, deps, space, lines):
    header = ["import "+d for d in deps]+[
        "", "namespace "+space, "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open Erdos142Interval90.SparseCentral", "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
    (build/(name+".lean")).write_text("\n".join(header+lines+["", "end "+space, ""]),
                                     encoding="utf-8", newline="\n")
    stock.kernel(build,name)
    return name

base = "SparseCentralData"
lines = render_tables(33,caps)
for f in (2,3):
    ws=[w for w in range(4096) if w.bit_count()==f]
    lines += [f"def fronts{f} : List Nat := {ws}",
              f"theorem small{f} : possibleFronts {f} = fronts{f} := by decide +kernel"]
compile_source(base,["SparseCentral","ForwardCap32","ForwardCap33"],scope,lines)
records={}
final_modules=[]
for population, node_count in ((18,705001),(19,34649)):
    fixed=21-population
    block=families[population]
    tails=[r["tail"] for r in block]
    assert tails==sorted(set(tails))
    space=scope+f".K{population}"
    census=f"SparseDenseTail{population}"
    def tail_module(name, deps, namespace, contents):
        return compile_source(name,deps,namespace,["open "+scope]+contents)
    rec=check_prefix(33,0,0,population,tails,caps,1536,base,space,census,tail_module)
    assert rec["nodes"]==node_count
    records[population]=rec
    pages=[]
    for pos in range(0,len(block),16):
        local=block[pos:pos+16]
        ts=[r["tail"] for r in local]
        ws=[w for r in local for w in r["words"]]
        assert all(0<=w<2**45 and w.bit_count()==21 for w in ws)
        page=pos//16
        name=f"SparseTail{population}Page{page:03}"
        left=f"tails{page:03}"; right=f"selected{page:03}"; fact=f"covers{page:03}"
        compile_source(name,[base],space,["open "+scope, f"def {left} : List Nat := {ts}",
            f"def {right} : List Nat := {ws}", f"theorem {fact} : Cover fronts{fixed} {left} {right} :=",
            "  Cover.checked (by decide +kernel)"])
        pages.append((name,left,right,fact))
    join=[]
    def merge(seq):
        if len(seq)==1:
            return seq[0][1:]
        mid=len(seq)//2
        a,x,la=merge(seq[:mid]);b,y,lb=merge(seq[mid:])
        tag=str(len(join))
        t="pool"+tag;w="outputs"+tag;h="joined"+tag
        join.extend([f"def {t} := {a} ++ {b}", f"def {w} := {x} ++ {y}",
                     f"theorem {h} : Cover fronts{fixed} {t} {w} := Cover.append {la} {lb}"])
        return t,w,h
    t,w,h=merge(pages)
    join += [f"def selected := {w}",f"private theorem aligned : {space}.words = {t} := by decide +kernel",
        "theorem member {s : Nat → Bool} (free : Free s 45)",
        f"    (front : count s 0 12 = {fixed}) (tail : count s 12 33 = {population}) : mask s 0 45 ∈ selected := by",
        f"  have first := front_mem s front",f"  rw [small{fixed}] at first",
        f"  have size : count (fun i => s (12+i)) 0 33 = {population} := by",
        "    simpa only [count_translate,Nat.add_zero] using tail",
        "  have last := covered (fun i => s (12+i)) (last_free free) rfl size",
        f"  have physical : mask s 12 33 ∈ {space}.words := by",
        "    simpa only [Erdos142Interval90.TwoBlockCensus.shift_mask,Nat.add_zero] using last",
        "  rw [aligned] at physical",
        f"  exact present free first physical {h}"]
    final_modules.append(compile_source(f"SparseTail{population}Complete",[census]+[p[0] for p in pages],
                                         space,["open "+scope]+join))

whole="SparseCentralCatalogue"
compile_source(whole,final_modules,scope,[
    "def originalWords := K18.selected ++ K19.selected",
    "theorem all_halves {s : Nat → Bool} (free : Free s 45) (size : count s 0 45 = 21)",
    "    (few : count s 0 12 ≤ 3) : mask s 0 45 ∈ originalWords := by",
    "  have parts : count s 0 45 = count s 0 12 + count s 12 33 := count_append s 0 12 33",
    "  have last : count s 12 33 ≤ 19 := bound_sound ForwardCap33.all free 12 33 (by decide)",
    "  have choices : count s 0 12 = 3 ∨ count s 0 12 = 2 := by omega",
    "  rcases choices with three | two",
    "  · exact List.mem_append.mpr (Or.inl (K18.member free three (by omega)))",
    "  · exact List.mem_append.mpr (Or.inr (K19.member free two (by omega)))",
    "theorem all_right {s : Nat → Bool} (free : Free s 90) (size : count s 45 45 = 21)",
    "    (few : count s 45 12 ≤ 3) : mask s 45 45 ∈ originalWords := by",
    "  have pop : count (fun i => s (45+i)) 0 45 = 21 := by simpa only [count_translate,Nat.add_zero] using size",
    "  have initial : count (fun i => s (45+i)) 0 12 ≤ 3 := by simpa only [count_translate,Nat.add_zero] using few",
    "  simpa only [Erdos142Interval90.TwoBlockCensus.shift_mask,Nat.add_zero] using all_halves (right_free free) pop initial",
    "theorem catalogue_size : originalWords.length = 1303 := by decide +kernel",
])
audit=stock.audit(build,"AuditSparseCentralCatalogue",[(whole,scope+"."+name)
                for name in ("all_halves","all_right","catalogue_size")])
receipt=dict(source=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=compiler,command=sys.argv,
    tails=records,physical_words=1303,front_tests=235796,axioms=audit,exit_status=0)
(build/"sparse-central-catalogue.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
