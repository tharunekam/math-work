"""Emit the survivor’s concrete pattern cases, signs, and oriented edge witnesses."""
from pathlib import Path
import itertools,ast
out=Path(__file__).parent
s=(out/'DuoBase.lean').read_text()
records=ast.literal_eval('['+s.split('def patterns : Array (List Int) := #[',1)[1].split('\n]\n',1)[0]+']')
ps=[r for r in records if all(x==0 or ((1930>>(abs(x)-1)) & 1) for x in r)]
rows=[[-10,0,4,8],[-4,-2,-2,8],[-9,-2,0,11],[-10,-10,9,11]]
def vec(t):return '['+','.join(map(str,t))+']'
def mark(p):
 for i,r in enumerate(rows):
  if p==r:return i+1
  if p==sorted(-x for x in r):return -i-1
 return 0
v=[(i,j) for i in range(4) for j in range(-3,4) if 0<abs(i)+abs(j)<=3 and (i>0 or j>0)]
ed=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]
def fc(a,b,c):
 xy=tuple(ed[a][k]-ed[b][k]+ed[c][k] for k in range(2))
 return 0 if xy==(0,0) else (1+v.index(xy) if xy in v else -1-v.index(tuple(-x for x in xy)))
def row(a,b,c,d,e,f):return sorted([fc(d,e,f),-fc(b,c,f),fc(a,c,e),-fc(a,b,d)])
edges=[next(x for x in itertools.product(range(5),repeat=6) if row(*x)==r) for r in rows]
s='''import Semantics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
namespace W01MO364725.TwoComponent
set_option maxHeartbeats 2000000

theorem survivor_support : indices.filter (selected survivor) = [1,3,7,8,9,10] ∧
    ((indices.filter (selected survivor)).map tvec) =
      [(0,2),(1,-2),(1,2),(2,-1),(2,0),(2,1)] ∧ candidate survivor = true := by decide +kernel

'''
s+='def survivorPatterns : List (List Int) := ['+',\n'.join(vec(p) for p in ps)+']\n'
s+='''
theorem survivor_records (t : List Int) (ht : t ∈ patterns.toList) (hf : fits survivor t = true) :
    t ∈ survivorPatterns := by
  have h : patterns.toList.all (fun p => !fits survivor p || survivorPatterns.contains p) = true := by decide +kernel
  simpa [hf] using List.all_eq_true.mp h t ht
'''
s+='theorem actual_templates :\n    '+' ∧\n    '.join('ordered '+' '.join(map(str,x))+' = '+vec(r) for x,r in zip(edges,rows))+' := by decide +kernel\n'
s+='''
noncomputable section
def unit (i : Nat) : Space := Finsupp.single i 1
-- A,B,C,D,E,F have zero-based indices 9,1,7,3,10,8.
def r₁ : Space := unit 7 + unit 3 - unit 9
def r₂ : Space := unit 7 - unit 3 - (unit 1 + unit 1)
def r₃ : Space := unit 10 - unit 8 - unit 1
def r₄ : Space := unit 10 + unit 8 - (unit 9 + unit 9)
'''
rr=['r₁','r₂','r₃','r₄']
for j,p in enumerate(ps):
 k=mark(p)
 rhs=(rr[abs(k)-1] if k>0 else '-'+rr[abs(k)-1]) if k else '0'
 s+=f"theorem physicalRow{j} : relation {vec(p)} = {rhs} := by\n"
 s+='  norm_num [relation,oneFace,unit'+(','+rr[abs(k)-1] if k else '')+', Finsupp.single_neg]'+('\n  abel' if k else '')+'\n'
s+='''
theorem survivor_class (t : List Int) (ht : t ∈ patterns.toList) (hf : fits survivor t = true) :
    relation t ∈ ([0,r₁,-r₁,r₂,-r₂,r₃,-r₃,r₄,-r₄] : List Space) := by
  have hh := survivor_records t ht hf
  simp only [survivorPatterns,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with '''+' | '.join('rfl' for _ in ps)+'\n'
s+=''.join(f'  · simp [physicalRow{j}]\n' for j in range(len(ps)))
s+='''
/-- Four independent genuine relation vectors, over the rationals. -/
theorem survivor_independent (a b c d : ℚ) (h : a • r₁ + b • r₂ + c • r₃ + d • r₄ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hC := DFunLike.congr_fun h 7
  have hD := DFunLike.congr_fun h 3
  have hE := DFunLike.congr_fun h 10
  have hF := DFunLike.congr_fun h 8
  norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.single_apply,Finsupp.smul_apply] at hC hD hE hF
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The two coordinate equations give an explicit expression in those four rows. -/
theorem survivor_generates (a b c d e f : ℚ) (hx : 2*a+c+d+2*e+2*f=0)
    (hy : 2*b+2*c-2*d+e-f=0) :
    a • unit 9 + b • unit 1 + c • unit 7 + d • unit 3 + e • unit 10 + f • unit 8 =
      ((c+d)/2) • r₁ + ((c-d)/2) • r₂ + ((e-f)/2) • r₃ + ((e+f)/2) • r₄ := by
  ext i
  by_cases hA : i = 9
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; linarith
  by_cases hB : i = 1
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; linarith
  by_cases hC : i = 7
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; ring
  by_cases hD : i = 3
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; ring
  by_cases hE : i = 10
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; ring
  by_cases hF : i = 8
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; ring
  simp [r₁,r₂,r₃,r₄,unit,Ne.symm hA,Ne.symm hB,
    Ne.symm hC,Ne.symm hD,Ne.symm hE,Ne.symm hF]

#print axioms survivor_support
#print axioms survivor_records
#print axioms actual_templates
#print axioms survivor_class
#print axioms survivor_independent
#print axioms survivor_generates
end
end W01MO364725.TwoComponent
'''
(out/'Survivor.lean').write_text(s)
