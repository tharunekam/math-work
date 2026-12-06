#!/usr/bin/env python3
"""Render the 116 pinned physical obstructions as kernel-reducible Lean certificates."""
import hashlib,json,sys
from pathlib import Path
src,initial,out=map(Path,sys.argv[1:])
assert hashlib.sha256(src.read_bytes()).hexdigest()=='4b76e3936aacf4f8c85aa682020c8f1a15916aff37598d30b0e4f67e797ac7a0'
corpus=json.loads(src.read_bytes())['records']
assert len(corpus)==116
original=dict(tuple(map(int,l.split())) for l in initial.read_text().splitlines())
assert len(original)==109
namespace='PlaneTranslateCertificate.SignedJoinTrace.Forest.Specimen323'
out.mkdir(parents=True,exist_ok=True)
def pairs(ps):return '['+', '.join(f'({a}, {b})' for a,b in ps)+']'
def tuple_term(ps):return '⟨'+', '.join(map(str,ps))+'⟩'
def tern_minus(x,y):return sum(((x//3**j-y//3**j)%3)*3**j for j in range(7))
base=f"""import ForestSignedClause

namespace {namespace}

/-- The signed sums at the 109 prescribed directions of the bare Bose fragment. -/
def originalSigns : List (Nat × Nat) := {pairs(sorted(original.items()))}

/-- Check the trace and its use of the prescribed signs. -/
def accepts (r : Certificate) : Bool :=
  r.checked && r.original.all (fun p => decide (p ∈ originalSigns))

theorem excludes_of_accepts {{Plane : Type}} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (original : ∀ p ∈ originalSigns, D p.1 = p.2)
    (r : Certificate) (ok : accepts r = true)
    (extra : ∀ o ∈ r.families, D o.d = o.total) : False := by
  obtain ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp ok
  apply checked_excludes I D C E cover cap r ht _ extra
  intro p hp
  exact original p (of_decide_eq_true (List.all_eq_true.mp hs p hp))

end {namespace}
"""
(out/'Specimen323ForestSigns.lean').write_text(base)
chunks=[]
for start in range(0,len(corpus),8):
 tag=f'Batch{start//8+1:02}';module='Specimen323Forest'+tag;chunks.append((module,tag))
 bits=['import Specimen323ForestSigns','',f'namespace {namespace}.{tag}','','set_option maxHeartbeats 4000000','set_option maxRecDepth 8192','']
 names=[]
 for index,row in enumerate(corpus[start:start+8],start):
  name=f'c{index:03}';names.append(name);families=[]
  for d,t in row['extra_signed_families']:
   families.append(tuple_term([d,t,d,tern_minus(t,d)]))
  a,b,c=row['initial_triple']
  bits.extend([f'private def {name} : Certificate where','  original := '+pairs(row['original_signed_cells_used']),'  families := ['+', '.join(families)+']',f'  a := {a}',f'  b := {b}',f'  c := {c}','  joins := ['+',\n    '.join(tuple_term(j) for j in row['trace'])+']',f'private theorem {name}_ok : accepts {name} = true := by decide',''])
 bits.extend(['def records : List Certificate := ['+', '.join(names)+']','','theorem all_accepted : records.all accepts = true := by','  simp [records, '+', '.join(n+'_ok' for n in names)+']','',f'end {namespace}.{tag}',''])
 (out/(module+'.lean')).write_text('\n'.join(bits))
text='\n'.join('import '+m for m,t in chunks)+f'\n\nnamespace {namespace}\n\n'
text+='def forest : List Certificate :=\n  '+' ++\n  '.join(t+'.records' for m,t in chunks)+'\n\n'
text+='theorem size_forest : forest.length = 116 := by decide\n\n'
text+='theorem all_forest_accepted : forest.all accepts = true := by\n  simp only [forest, List.all_append, '+', '.join(t+'.all_accepted' for m,t in chunks)+']\n'
text+='''
/-- With the specimen's exact original signed facts, none of the 116 conjunctions
    can be realized in a plane system with the stated signed incidence laws and capacity. -/
theorem no_forest_conjunction {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (original : ∀ p ∈ originalSigns, D p.1 = p.2)
    (r : Certificate) (hr : r ∈ forest) (extra : ∀ o ∈ r.families, D o.d = o.total) : False :=
  excludes_of_accepts I D C E cover cap original r
    (List.all_eq_true.mp all_forest_accepted r hr) extra
'''
text+=f'\nend {namespace}\n'
(out/'Specimen323AllForestClauses.lean').write_text(text)
pub=['excludes_of_accepts','size_forest','all_forest_accepted','no_forest_conjunction']+[t+'.all_accepted' for _,t in chunks]
(out/'AuditForest116.lean').write_text('import Specimen323AllForestClauses\n'+'\n'.join('#print axioms '+namespace+'.'+decl for decl in pub)+'\n')
