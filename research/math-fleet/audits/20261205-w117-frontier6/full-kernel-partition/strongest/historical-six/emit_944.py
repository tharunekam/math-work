"""Bind an original-CNF consequence of the verified six-red geometry to historical terminal 944 via a sparse ordinary RUP trace."""
from pathlib import Path
import hashlib,json,collections
d=Path(__file__).resolve().parent
a=json.loads((d/'minimal944.json').read_bytes())
cube=a['smallest'];full=a['guard'];learned=a['learned_global_six']
raw=(d.parents[2]/'input/inputs/formula.cnf').read_bytes()
assert hashlib.sha256(raw).hexdigest()==a['source_sha256']
original=[tuple(map(int,line.split()[:-1])) for line in raw.decode().splitlines()[1:]]
rows=[*(tuple([x]) for x in cube),*original,tuple(learned)]
values={};parents={};order=[]
def advance():
 for i,c in enumerate(rows):
  if any(v in values for v in c):continue
  unknown=[x for x in c if -x not in values]
  if len(unknown)>1:continue
  deps=[values[-v] for v in c if -v in values];parents[i]=deps;order.append(i)
  if not unknown:return i
  values[unknown[0]]=i
 return None
for repeat in range(279):
 fail=advance()
 if fail is not None:break
else:raise ValueError('missing contradiction')
wanted=set()
def visit(n):
 if n in wanted:return
 wanted.add(n)
 for v in parents[n]:visit(v)
visit(fail);picked=[x for x in order if x in wanted]
assert len(set(picked))==len(picked) and len(rows)-1 in wanted
def pair(x):return f"({abs(x)-1}, {'true' if x>0 else 'false'})"
def fmt(xs):return '['+', '.join(xs)+']'
def origin(n):
 c=rows[n]
 if n<len(cube):return '.guard '+pair(c[0])
 if len(c)==1:return {-278:'.end277',-277:'.end276'}[c[0]]
 if len(c)==2:return '.pair '+str(278+ c[-1])
 if len(c)==15:return '.witness'
 return f".{'blue' if c[0]>0 else 'red'} {abs(c[1])-abs(c[0])-1} {abs(c[0])-1}"
ids=[i for i in picked if i!=len(rows)-1]
nd={k:j+2 for j,k in enumerate(ids)};nd[len(rows)-1]=1
hints=[nd[i] for i in picked]
# A second verifier on the reduced ordered table checks all unit and conflict steps.
db=[learned]+[rows[i] for i in ids];false=set()
for j,i in enumerate(hints):
 rest=[x for x in db[i-1] if x not in false]
 if j+1==len(hints):assert rest==[]
 else:assert len(rest)==1;false.add(-rest[0])
s="""import SparseCore
import MathFleetF6Six3Original
namespace Green17Bridge.F6Historical944
open Sparse
open GreenHitting.MathFleetF6Six3
def boundary : List (Literal Nat) := CUBEDATA
def historical : List (Literal Nat) := HISTDATA
def rows : List Origin := ORIGINS
def negativeSix : CNF.Clause Nat := seed.map fun x => (x, false)
def projected : CNF Nat := ⟨(negativeSix :: rows.map Origin.clause).toArray⟩
def trace : List RUP.Step := [([], HINTDATA)]
theorem negativeSix_satisfied (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    negativeSix.eval f = true := by
  have hn := sixOriginal f hf
  by_contra he
  apply hn
  intro x hx
  cases h : f x with
  | true => rfl
  | false =>
    exfalso
    apply he
    apply List.any_eq_true.mpr
    exact ⟨(x, false), List.mem_map.mpr ⟨x, hx, rfl⟩, by simp [h]⟩
theorem boundary_excluded (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (hc : MatchesCube f boundary) : False := by
  have good : rows.all (Origin.valid boundary) = true := by decide +kernel
  have checked : RUP.replay projected.clauses trace = true := by decide +kernel
  have hsat : projected.eval f = true := by
    rw [CNF.eval, projected, List.all_toArray, List.all_eq_true]
    intro c hm
    rcases List.mem_cons.mp hm with h | h
    · subst c
      exact negativeSix_satisfied f hf
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact r.satisfied boundary f hf hc (List.all_eq_true.mp good r hr)
  exact Bool.noConfusion (hsat.symm.trans (RUP.sound projected trace checked f))
theorem historical944_excluded (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (hc : MatchesCube f historical) : False := by
  have covers : boundary.all (fun x => historical.contains x) = true := by decide +kernel
  exact boundary_excluded f hf (fun x hx => hc x (by simpa using List.all_eq_true.mp covers x hx))
end Green17Bridge.F6Historical944
#print axioms Green17Bridge.F6Historical944.boundary_excluded
#print axioms Green17Bridge.F6Historical944.historical944_excluded
"""
for key,v in [('CUBEDATA',fmt(map(pair,cube))),('HISTDATA',fmt(map(pair,full))),('ORIGINS',fmt(origin(i) for i in ids)),('HINTDATA',fmt(map(str,hints)))]:s=s.replace(key,v)
p=d/'F6Historical944.lean';p.write_text(s)
r=dict(full_guard=full,reduced_guard=cube,original_rows_with_guards=[dict(ordinal=n,clause=rows[n],origin=origin(n)) for n in ids],six_negative=learned,hints=hints,source_sha256=hashlib.sha256(s.encode()).hexdigest(),distinct_input_origins=len(ids),used_assumptions=sum(n<len(cube) for n in ids),learned_occurrences=hints.count(1))
(d/'historical944-trace.json').write_text(json.dumps(r,indent=2)+'\n')
print('Original trace',len(cube),len(full),len(ids), 'hints',len(hints),r['used_assumptions'])
