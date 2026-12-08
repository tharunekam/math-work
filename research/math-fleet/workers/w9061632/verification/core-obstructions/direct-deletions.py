import json
from pathlib import Path
models=json.load(open('critical-through-ten.json'))+json.load(open('cores-11.json'))
def code(row):
 order=sorted(range(len(row)),key=lambda i:sum(bool(row[i]&b) for b in row),reverse=True)
 colors=[-1]*len(row); stock=[0]*5
 def find(t):
  if t==len(row):return True
  i=order[t];m=row[i]
  for c,s in enumerate(stock):
   if s&m:continue
   colors[i]=c;stock[c]=s|m
   if find(t+1):return True
   stock[c]=s
   if s==0:break
  return False
 assert find(0)
 return sum(v*5**i for i,v in enumerate(colors))
def lit(s):return '['+', '.join(map(str,s))+']'
for g in range(3,28):
 rows=models[8*g:8*g+8];group=f'{g:02d}';dest=Path('core-deletions')/f'Del{group}.lean'
 cases=''.join(f'  if r = {lit(row)} then {lit([code(row[:i]+row[i+1:]) for i in range(len(row))])} else\n' for row in rows)+'  []'
 s=f"""module
public import CoreDeletionCode
public import Neg{group}
import all Neg{group}

public section
namespace E19Positive.Common{group}
open E19Negative.Common{group}

def words (r : List Nat) : List Nat :=
{cases}

set_option maxHeartbeats 0 in
theorem all_deletions :
    rows.all (fun r => (List.range r.length).all fun i =>
      E19Obstruction.replay (r.eraseIdx i) ((words r)[i]?.getD 0) (fun _ : Fin 5 => 0)) = true := by
  decide +kernel

theorem proper_after_erasing (r : List Nat) (hr : r ∈ rows) (i : Nat) (hi : i < r.length) :
    ∃ zs : List (Nat × Fin 5), zs.map Prod.fst = r.eraseIdx i ∧
      zs.Pairwise (fun p q => p.2 = q.2 → p.1 &&& q.1 = 0) := by
  have all := List.all_eq_true.mp all_deletions r hr
  have yes := List.all_eq_true.mp all i (List.mem_range.mpr hi)
  obtain ⟨zs,exactRows,proper,_⟩ := E19Obstruction.sound _ _
    (E19Obstruction.search_of_replay _ _ _ yes)
  exact ⟨zs,exactRows,proper⟩

#print axioms all_deletions
#print axioms proper_after_erasing
end E19Positive.Common{group}
"""
 dest.write_text(s)
