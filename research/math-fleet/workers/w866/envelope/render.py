"""Materialize the integer rulers, finite order certificates, and the two interval theorems."""
import csv
import hashlib
import importlib.util
import json
from pathlib import Path

def render(folder, lower):
    with (folder/"rulers.csv").open() as f:
        rows=[(int(r["m"]),r["family"],*(int(r[k]) for k in ("q","d","start","width","gain"))) for r in csv.DictReader(f)]
    lo,hi=rows[0][0],rows[-1][0]
    assert [r[0] for r in rows]==list(range(lo,hi+1)) and {r[-1] for r in rows}<={4,5}
    excluded=[r[0] for r in rows if r[-1]<5]
    first_five=(max(excluded)+1) if excluded else lo
    phases=lower/"fifth-phases-65536.txt"
    assert hashlib.sha256(phases.read_bytes()).hexdigest()=="b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1"
    archive={r[0]:r for r in (list(map(int,l.split())) for l in phases.read_text().splitlines())}
    spec=importlib.util.spec_from_file_location("phase_recovery",lower/"phase-integer-powers/generate_phase_integer_powers.py")
    recover=importlib.util.module_from_spec(spec);spec.loader.exec_module(recover)
    explicit=json.loads((folder/"modular-bases.json").read_text())
    modules={}
    preamble=["","namespace W866.RulerEnvelope","","open W866.SidonCrops",""]
    end=["","end W866.RulerEnvelope",""]
    name="EnvelopeProfile"
    nums=", ".join(map(str,excluded))
    intro=["import EnvelopeBounds",*preamble,
        f"def exceptions : Finset ℕ := {{{nums}}}" if nums else "def exceptions : Finset ℕ := ∅",
        "def gainAt (m : ℕ) : ℕ := if m ∈ exceptions then 4 else 5",*end]
    modules[name]="\n".join(intro)
    families=sorted({(r[1],r[2]) for r in rows})
    locations={}
    moduli={}
    for start in range(0,len(families),8):
        name=f"EnvelopeBases{start}";src=["import EnvelopeProfile",*preamble]
        for family,q in families[start:start+8]:
            locations[family,q]=name
            if family=="Bose" and q==archive[q][1]:
                _,p,_,_,t,n,u,v=archive[q]
                mod=q*q-1;marks=[]
                for i in range(mod):
                    if u==1:marks.append(i)
                    u,v=v,(t*v-n*u)%p
            elif family=="Bose":
                mod=q*q-1;marks=recover.recover(archive[q])[1]
            else:
                rec=explicit[f"{family}{q}"]
                marks,mod=rec["marks"],rec["modulus"]
            assert marks==sorted(set(marks)) and marks[0]>=0 and marks[-1]<mod
            moduli[family,q]=mod
            src.extend([f"def base{family}{q} : List ℕ := [",
                "  "+",\n  ".join(", ".join(map(str,marks[j:j+12])) for j in range(0,len(marks),12))+"]",""])
        modules[name]="\n".join(src+end)
    ranges=[]
    for start in range(0,len(rows),12):
        cases=rows[start:start+12];a,b=cases[0][0],cases[-1][0]
        name=f"EnvelopeOrders{a}";ranges.append((a,b))
        imports=sorted({locations[family,q] for _,family,q,*_ in cases})
        src=[*("import "+i for i in imports),*preamble,
             "set_option maxRecDepth 200000","set_option maxHeartbeats 50000000",""]
        for m,family,q,d,j,width,gain in cases:
            assert width<=(m-gain)**2
            src.extend([f"private theorem order{m} : {m} ≤ capacity (({m} - gainAt {m}) ^ 2) :=",
              f"  order_of_certificate (m := {m}) (gain := gainAt {m}) (xs := marks base{family}{q} {moduli[family,q]} {d} {j} {m}) (by decide +kernel)",""])
        src.extend([f"theorem range{a} (m : ℕ) (hl : {a} ≤ m) (hh : m ≤ {b}) :",
                  "    m ≤ capacity ((m - gainAt m) ^ 2) := by"])
        for m,*_ in cases[:-1]:
            src.extend([f"  by_cases eq{m} : m = {m}",f"  · subst m; exact order{m}"])
        src.extend([f"  have eq : m = {b} := by omega","  subst m",f"  exact order{b}"])
        modules[name]="\n".join(src+end)
    def combine(items,indent):
        if len(items)==1:return [indent+f"exact range{items[0][0]} m (by omega) (by omega)"]
        cut=len(items)//2;v=items[cut-1][1]
        l=combine(items[:cut],indent+"  ");r=combine(items[cut:],indent+"  ")
        return [indent+f"by_cases h{v} : m ≤ {v}",indent+"· "+l[0].lstrip(),*l[1:],indent+"· "+r[0].lstrip(),*r[1:]]
    src=[*(f"import EnvelopeOrders{a}" for a,b in ranges),"import FormalConjectures.ErdosProblems.«30»",*preamble,
         "set_option maxHeartbeats 4000000","",
         f"theorem all_orders (m : ℕ) (hl : {lo} ≤ m) (hh : m ≤ {hi}) :",
         "    m ≤ capacity ((m - gainAt m) ^ 2) := by",*combine(ranges,"  "),"",
         f"theorem four_above_sqrt (N : ℕ) (hl : {(lo-4)**2} ≤ N) (hu : N < {(hi+1-4)**2}) :",
         "    N.sqrt + 4 ≤ Erdos30.h N := by",
         f"  refine interval_of_orders (lo := {lo}) (hi := {hi}) (gain := 4) (by decide) ?_ N hl hu",
         "  intro m hm hn","  apply (all_orders m hm hn).trans","  apply capacity_mono",
         "  apply Nat.pow_le_pow_left","  unfold gainAt","  split <;> omega","",
         f"theorem five_above_except (N : ℕ) (hl : {(lo-5)**2} ≤ N) (hu : N < {(hi+1-5)**2})",
         "    (allowed : N.sqrt + 5 ∉ exceptions) : N.sqrt + 5 ≤ Erdos30.h N := by",
         f"  have lb : {lo-5} ≤ N.sqrt := Nat.le_sqrt'.2 hl",
         f"  have ub : N.sqrt < {hi+1-5} := Nat.sqrt_lt'.2 hu",
         "  have fit := all_orders (N.sqrt + 5) (by omega) (by omega)",
         "  rw [gainAt, if_neg allowed, Nat.add_sub_cancel] at fit",
         "  exact fit.trans (capacity_mono (Nat.sqrt_le' N))","",
         f"theorem five_above_sqrt (N : ℕ) (hl : {(first_five-5)**2} ≤ N) (hu : N < {(hi+1-5)**2}) :",
         "    N.sqrt + 5 ≤ Erdos30.h N := by",
         f"  have lb : {first_five-5} ≤ N.sqrt := Nat.le_sqrt'.2 hl",
         "  apply five_above_except N (by omega) hu",
         "  simp [exceptions] <;> omega",*end,
         "#print axioms W866.RulerEnvelope.four_above_sqrt","#print axioms W866.RulerEnvelope.five_above_except",
         "#print axioms W866.RulerEnvelope.five_above_sqrt",""]
    modules["EnvelopeVerified"]="\n".join(src)
    return modules
