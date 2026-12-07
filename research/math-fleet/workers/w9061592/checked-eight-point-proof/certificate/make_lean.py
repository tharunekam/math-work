"""Emit the kernel-reduced eight-point RUP proof in the namespace of EightBase."""
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
nine=(ROOT/'rup-template.txt').read_text()
data=json.loads((ROOT/'rup.json').read_text())
base=data['base_count'];cs=[int(s,16) for s in data['clauses']];hs=data['hints']
assert base==966 and len(cs)==base+len(hs) and cs[-1]==0

def snippet(a,b):return nine[nine.index(a):nine.index(b)]
code=['''/-! The bitset RUP soundness argument below follows the stock-checked nine-point
certificate by the author of proofs/Erdos107.erdos_107.R1.H1.R1.H1.lean.
All clauses, propagation hints, and their kernel evaluations below are for eight points. -/
open Std.Sat Std.Tactic.BVDecide
''',snippet('def mask (','def clauseBits0 :')]

def store(name,items):
    width=48;groups=[items[i:i+width] for i in range(0,len(items),width)]
    for i,group in enumerate(groups):
        code.append(f'private def {name}Row{i} : Array ℕ := #[\n  '+',\n  '.join(map(hex,group))+']\n')
    code.append(f'private def {name}Rows : Array (Array ℕ) := #['+
                ', '.join(f'{name}Row{i}' for i in range(len(groups)))+']\n')
    code.append(f'def {name} (i : ℕ) : ℕ := (getElem! (getElem! {name}Rows (i/{width})) (i%{width}))\n')

store('clauseBits',cs)
assert max(h for row in hs for h in row)<2047
store('hintBits',[sum((h+1)<<(11*i) for i,h in enumerate(row)) for row in hs])
code.append('''def reasons (i : ℕ) : List ℕ :=
  let n := hintBits (i-966)
  (List.range ((n.log2 / 11) + 1)).map fun j => (n >>> (11*j)) % 2048 - 1

def inputClause (i : ℕ) : CNF.Clause ℕ :=
  if i < 840 then (quadRules (quads.getD (i/12) default)).getD (i%12) []
  else if i < 896 then excludeFive (fives.getD (i-840) default)
  else excludeCap (quads.getD (i-896) default)
''')
code.append(snippet('lemma getD_mem','lemma input_mem'))
code.append('''lemma input_mem {i : ℕ} (hi : i < 966) : inputClause i ∈ formula.clauses := by
  simp only [formula, List.mem_toArray, List.mem_append, inputClause]
  split
  · rename_i h
    apply Or.inl
    apply Or.inl
    apply List.mem_flatMap.mpr
    have hq : i/12 < quads.length := by change i/12 < 70; omega
    refine ⟨_, getD_mem _ _ _ hq, getD_mem _ _ _ ?_⟩
    have hl (q : Quad) : (quadRules q).length = 12 := by obtain ⟨a,b,c,d⟩ := q; rfl
    rw [hl]; omega
  · rename_i h
    split
    · rename_i j
      apply Or.inl
      apply Or.inr
      exact List.mem_map.mpr ⟨_, getD_mem _ _ _ (by change i-840 < 56; omega), rfl⟩
    · rename_i j
      apply Or.inr
      exact List.mem_map.mpr ⟨_, getD_mem _ _ _ (by change i-896 < 70; omega), rfl⟩
''')
code.append(snippet('def matchInput','lemma inputs0'))
nc=24;nr=32
for i in range(0,base,nc):
    code.append(f'private theorem inputs{i} : (List.range {min(nc,base-i)}).all (fun j => matchInput ({i}+j)) = true := by decide +kernel')
for i in range(0,len(hs),nr):
    code.append(f'private theorem block{i} : verifyBlock clauseBits reasons {base+i} {min(nr,len(hs)-i)} = true := by decide +kernel')
tail=['''theorem checked (s : ℕ → Bool) : formula.eval s = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hs : ∀ c ∈ formula.clauses, c.eval s = true := Array.all_eq_true_iff_forall_mem.mp h
  have input0 : ∀ i < 0, matchInput i = true := by omega''']
ref='input0'
for i in range(0,base,nc):
    new=f'agree{i}';tail.append(f'  have {new} := extendInput {ref} inputs{i}');ref=new
tail.append(f'''  have start : ∀ i < {base}, Holds s (clauseBits i) := by
    intro i hi
    rw [beq_iff_eq.mp ({ref} i hi)]
    exact holds_of_eval (hs _ (input_mem hi))''')
ref='start'
for i in range(0,len(hs),nr):
    new=f'h{i}';tail.append(f'  have {new} := extend {ref} {min(nr,len(hs)-i)} block{i}');ref=new
tail.append(f'''  obtain ⟨j,hj,_⟩ := {ref} {len(cs)-1} (by decide)
  have he : clauseBits {len(cs)-1} = 0 := by decide +kernel
  simp [he] at hj''')
code.append('\n'.join(tail))
body='\n\n'.join(code)+'\n'
(ROOT.parent/'CertificateBody.lean.inc').write_text(body)
(ROOT.parent/'EightCertificate.lean').write_text('import EightBase\n\nnamespace OMA.Pentagon8\n\n'+body+'\nend OMA.Pentagon8\n\n#print axioms OMA.Pentagon8.checked\n')
