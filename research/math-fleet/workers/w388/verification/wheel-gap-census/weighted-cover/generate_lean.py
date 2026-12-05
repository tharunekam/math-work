from pathlib import Path
import json, itertools
from verify_weighted import PRIMES, inspect_certificate

def pairs(xs):
    return '['+','.join(f'({a},{b})' for a,b in xs)+']'
def args(digits):
    return ' '.join(f'(h{p} : a {p} % {p} = {c})' for p,c in zip(PRIMES,digits))
def names(ds):
    return 'case_'+'_'.join(str(r) for r in ds)
rows=json.loads(Path('weighted-73.json').read_bytes())
root=Path('generated')
root.mkdir(exist_ok=True)
common='''prelude
import Init.Omega
import Init.Data.List.Lemmas
namespace WheelWeighted73

def oddPrimes : List Nat := '''+str(PRIMES).replace(' ','')+'''

def Covered (a : Nat → Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 95 → ∃ p ∈ oddPrimes, i%p=a p%p

end WheelWeighted73
'''
(root/'WeightDomain.lean').write_text(common)
modules=[]
for i in range(3):
 for j in range(5):
    group=[r for r in rows if r[0][:2]==[i,j]]
    module=f'WeightCase{i}{j}'
    modules.append(module)
    lines=['prelude','import WeightDomain','import WeightedCapacity','','set_option maxRecDepth 2048','','namespace WheelWeighted73','']
    for digits,raw in group:
        w,f,b=inspect_certificate(digits,raw); name=names(digits)
        lines += [f'private def {name}_weights : WheelWeightedCover.Points := {pairs(w)}',
                  f'private def {name}_fixed : List (Nat × Nat) := {pairs(f)}',
                  f'private def {name}_bounds : List (Nat × Nat) := {pairs(b)}',
                  f'private theorem {name}_checked : WheelWeightedCover.valid',
                  f'    {name}_weights {name}_fixed {name}_bounds := by decide',
                  f'theorem {name} (a : Nat → Nat) {args(digits)} : ¬Covered a := by',
                  f'  apply WheelWeightedCover.excludes {name}_weights {name}_fixed {name}_bounds a {name}_checked',
                  '  intro z membership',
                  f'  simp only [{name}_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership',
                  '  rcases membership with '+(' | '.join('rfl' for _ in digits))+' <;> assumption','']
    lines+=['end WheelWeighted73',''];(root/(module+'.lean')).write_text('\n'.join(lines))
allnames={tuple(ds) for ds,ws in rows}
L=['prelude','import Init.Omega']+['import '+m for m in modules]+['','namespace WheelWeighted73','']
for p in PRIMES[:4]:
    ors=' ∨ '.join(f'n%{p}={r}' for r in range(p));L+=[f'private theorem classify{p} (n : Nat) : {ors} := by omega','']
L+=['theorem no_odd_cover (a : Nat → Nat) : ¬Covered a := by']
def write(ds,indent,lead):
    d=len(ds)
    if tuple(ds) in allnames:
        L.append(' '*indent+lead+'exact '+names(ds)+' a '+' '.join(f'h{p}' for p in PRIMES[:d]));return
    p=PRIMES[d];L.append(' '*indent+lead+f'rcases classify{p} (a {p}) with '+' | '.join([f'h{p}']*p))
    for r in range(p):write(ds+[r],indent+len(lead),'· ')
write([],2,'')
L+=['','#print axioms no_odd_cover','','end WheelWeighted73',''];(root/'WeightAll.lean').write_text('\n'.join(L))
print(len(rows),'certificates;',len(modules),'case modules')
