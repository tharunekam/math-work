"""Produce the complete finite Lean primal-dual certificates strictly below the first gap."""
import importlib.util
import json
import sys
from pathlib import Path

def helper(name):
    spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+".py"))
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

cert=helper("first-packing-transversal-gap")
library=helper("generate-residue-instances")
core=helper("generate-core-coprime")
D=Path(sys.argv[2])
D.mkdir(exist_ok=True)
w=json.loads(Path(sys.argv[1]).read_text())
fib=[0,1]
while fib[-1]<610:fib.append(fib[-1]+fib[-2])
universe={}
for s in range(2,len(fib)):
    for t in range(2,len(fib)):
        h=fib[s]+fib[t]**2
        if (fib[s]%2 or fib[t]%2) and h<=440:
            universe.setdefault(h,(s,t))
shifts=sorted(universe)
shift_index={v:i for i,v in enumerate(shifts)}
small=[w[str(i)] for i in range(443)]
primes=sorted({p for a in small for p in a['hitting_primes']})
prime_index={v:i for i,v in enumerate(primes)}
sk=max(1,(len(shifts)-1).bit_length())
dk=max(1,(len(primes)-1).bit_length())
ws=[]
ds=[]
ks=[]
for n,row in enumerate(small):
    cert.validate(n,shifts,row)
    ks.append(len(row['hitting_primes']))
    ws.append(core.packed([shift_index[h] for h in sorted(n-r for r in row['pairwise_coprime_residuals'])],sk))
    ds.append(core.packed([prime_index[p] for p in row['hitting_primes']],dk))
arr=library.array
base=f"""
def shiftData : Array CandidateStamp := {arr(f"({h},{universe[h][0]},{universe[h][1]})" for h in shifts)}
def primes : Array Nat := {arr(map(str,primes))}
def sizes : Array Nat := {arr(map(str,ks))}
def primalData : Array Nat := {arr(map(hex,ws))}
def dualData : Array Nat := {arr(map(hex,ds))}
def K (n : Nat) : Nat := sizes[n]!
def stamp (n : Nat) (i : Fin (K n)) : CandidateStamp :=
  shiftData[(primalData[n]! >>> ({sk}*i.val)) % {2**sk}]!
def divisor (n : Nat) (i : Fin (K n)) := primes[(dualData[n]! >>> ({dk}*i.val)) % {2**dk}]!
def shift (i : Fin {len(shifts)}) := shiftData[i.val]!.1
abbrev DualFacts (n : Nat) :=
  (∀ j : Fin (K n), 1<divisor n j) ∧
  (∀ i : Fin {len(shifts)}, 3≤n-shift i → (n-shift i)%2=1 → ∃ j : Fin (K n), divisor n j∣n-shift i)
def valid (n : Nat) : Bool := decide (DirectFacts (K n) 440 n (stamp n) ∧ DualFacts n)
private theorem finite_universe : ∀ s : Fin 15, ∀ t : Fin 9, 2≤s.val → 2≤t.val →
    (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h := fib s.val+fib t.val^2
    h≤440 → ∃ i : Fin {len(shifts)}, shift i=h := by decide +kernel
private theorem fib_step (n : Nat) : fib n≤fib (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change (fibPair n).2 ≤ (fibPair n).1+(fibPair n).2
    omega
private theorem fib_mono {{a b : Nat}} (h : a≤b) : fib a≤fib b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_step _)
private theorem in_universe {{h : Nat}} (e : Eligible h) (size : h≤440) : ∃ i : Fin {len(shifts)}, shift i=h := by
  obtain ⟨s,t,hs,ht,par,eq⟩ := e
  have sb : s<15 := by
    apply Classical.byContradiction
    intro bad
    have l := fib_mono (show 15≤s by omega)
    change 610≤fib s at l
    omega
  have tb : t<9 := by
    apply Classical.byContradiction
    intro bad
    have l := fib_mono (show 9≤t by omega)
    change 34≤fib t at l
    have sq := Nat.mul_le_mul l l
    change 1156≤fib t*fib t at sq
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at eq
    omega
  rw [←eq] at size ⊢
  exact finite_universe ⟨s,sb⟩ ⟨t,tb⟩ hs ht par size

theorem from_valid (n : Nat) (small : n<443) (good : valid n=true) :
    CandidateConclusion (K n) 440 n ∧ ¬Avoids (K n) n := by
  have facts : DirectFacts (K n) 440 n (stamp n) ∧ DualFacts n := of_decide_eq_true good
  refine ⟨conclusion_of_direct _ facts.1,?_⟩
  intro avoid
  obtain ⟨h,eligible,pos,odd,gap⟩ := avoid (divisor n) facts.2.1
  obtain ⟨i,eq⟩ := in_universe eligible (by omega)
  rw [←eq] at pos odd gap
  obtain ⟨j,hit⟩ := facts.2.2 i pos odd
  exact gap j hit
"""
ns="A154258.ResidueCertificate.Core.BeforeGap"
def emit(name,imports,body):
    # All helper imports are exported to keep the final quantifiers inspectable.
    return core.module(D,name,imports,ns,body)
p1=base.index("def primes")
p2=base.index("def shift (")
p3=base.index("abbrev DualFacts")
p4=base.index("private theorem finite_universe")
p5=base.index("theorem from_valid")
bounds=base[:p1]+base[p2:p3]+base[p4:p5].replace("private theorem in_universe","theorem in_universe")
bound_name=emit("CoreBeforeGapUniverse",["CoreDivisorAvoidance","CheckedRanges","Init.RCases"],bounds)
data_part=base[p1:p2]+base[p3:p4]
table_name=emit("CoreBeforeGapTable",[bound_name],data_part)
base_name=emit("CoreBeforeGapData",[table_name,"Init.RCases"],base[p5:])
parts=[]
for lo in range(0,443,4):
    hi=min(lo+4,443)
    body,end=library.range_certificate("piece","valid",hi-lo,1,lo)
    name=emit(f"CoreBeforeGap{lo:03}",[base_name],body)
    parts.append((name,lo,hi,end))
joins=[]
for j in range(0,len(parts),12):
    batch=parts[j:j+12]
    body,end=library.merge_ranges("zone","valid",[(a,b,c) for _,a,b,c in batch])
    name=emit(f"CoreBeforeZone{batch[0][1]:03}",[p[0] for p in batch],body)
    joins.append((name,batch[0][1],batch[-1][2],end))
body,end=library.merge_ranges("whole","valid",[(a,b,c) for _,a,b,c in joins])
body+=f"""
theorem agreement_before_443 (n : Nat) (small : n<443) :
    ∃ k B, CandidateConclusion k B n ∧ ¬Avoids k n :=
  ⟨K n,440,from_valid n small ({end} n (Nat.zero_le _) small)⟩
#print axioms agreement_before_443
"""
final=emit("CoreBeforeGap",[p[0] for p in joins],body)
(D/"first-gap-order.json").write_text(json.dumps([[bound_name,table_name,base_name],[p[0] for p in parts],[p[0] for p in joins],final])+"\n")
print(len(shifts), "eligible shifts;",len(parts),"finite blocks;",len(joins),"joins.")
