"""Generate the compact proper-subfield rejection packet from the degree-22 census's verified base."""
import csv
from pathlib import Path
from collections import Counter

here=Path(__file__).resolve().parent
rows=list(csv.DictReader((here/"base11.csv").open()))
M=2047
negative=[r for r in rows if r["uniformity_or_lower_bound"]=="6"]
survive=[int(r["d"]) for r in rows if r["uniformity_or_lower_bound"]!="6"]
assert len(negative)==145 and len(survive)==31
def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        b>>=1
        a<<=1
        if a&2048:a^=2053
    return v
def power(a,d):
    v=1
    while d:
        if d&1:v=mul(v,a)
        a=mul(a,a)
        d>>=1
    return v
def lean_list(s):
    return '['+','.join(map(str,s))+']'
def entry(r):
    d,b=[int(r[k]) for k in ["d","output"]]
    full=[y for i in range(3) for x in [int(r["x"+str(i)])] for y in (x,x^1)]
    assert len(set(full))==6 and all(power(x,d)^power(x^1,d)==b for x in full)
    diffs=sorted({x^y for x in full for y in full if x!=y})
    invs=[f'({x},{power(x,M-1)})' for x in diffs]
    return f'⟨{d},{b},{lean_list(full)},{lean_list(invs)}⟩'
defs=[]; names=[]
for i in range(0,len(negative),10):
    name=f"chunk{i//10:02d}"
    rows_l=',\n   '.join(entry(r) for r in negative[i:i+10])
    defs+= [f'def {name} : List ExclusionRow :=\n  [{rows_l}]',
            f'theorem {name}_checked : {name}.all accepts = true := by decide +kernel','']
    names.append(name)
preamble="""import PackedWitness
import FleetResearch.W23.A401119.Subfield

namespace MathFleet.W104.BaseEleven
open MathFleet.W23.A401119 OMA.S_oeis_a401119 MathFleet.W104.PackedWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

structure ExclusionRow where
  exponent : ℕ
  output : ℕ
  inputs : List ℕ
  inverses : List (ℕ × ℕ)
  deriving DecidableEq

def accepts (r : ExclusionRow) : Bool :=
  decide (r.exponent<2^11) && (decide (6 ≤ r.inputs.toFinset.card) &&
    rowCheck 11 5 11 r.exponent r.output r.inputs (fun a => (r.inverses.lookup a).getD 0))

theorem model : packedPow 11 5 2 12 (2^11)=2 := by decide +kernel

theorem sound (r : ExclusionRow) (h : accepts r=true) : 6 ≤ diffUnif 11 r.exponent := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1.trans (canonical_lower_bound _ _ _ _ _ _ _ (by decide) h.1 model h.2.2)
"""
tail=['def exclusions : List ExclusionRow := '+' ++ '.join(names),
      'theorem all_checked : exclusions.all accepts=true := by',
      '  simp [exclusions,List.all_append,'+','.join(n+'_checked' for n in names)+']','',
      'def survivors : List ℕ := '+lean_list(survive),'']
(here/'BaseEleven.lean').write_text(preamble+'\n'+'\n'.join(defs+tail)+'\n'+(here/'conclusion.txt').read_text()+'\nend MathFleet.W104.BaseEleven\n')
print(len(negative),len(survive),(here/'BaseEleven.lean').stat().st_size)
