from pathlib import Path
import re,sys
p=Path(__file__).resolve().parent
src,dest,worker=sys.argv[1:];s=Path(src).read_text();base,last={'W137':(4611,10730),'W132':(5112,8912)}[worker];
a=s.index('namespace W93Rup');z=s.index('end W93Rup',a)+len('end W93Rup');f=p/'FusedSound.lean';generic=f.read_text().split('import Std\n',1)[1].split('#print axioms')[0];s=s[:a]+'''namespace W93Rup
abbrev Clause := List Nat
def Satisfied (p : Nat → Prop) (clause : Clause) : Prop := ∃ l ∈ clause, p l
end W93Rup
\n'''+generic+s[z:]; a=s.index('namespace '+worker+'Proof');b=s.index('def rangeOK ',a)
if worker=='W137':
 a=s.index('/-- Reconstruct a unit-propagation order',a);s=s[:a]+'''def candidates (i : Nat) : List Nat :=
  let words := reasonSet (reasonRead (reasonGroup (i - 4611)))
  (words.foldr (setExpand 4) []).filter (fun j => j < i)
\n'''+s[b:]
else:
 a=s.index('def rowOK ',a);s=s[:a]+'''def candidates (i : Nat) : List Nat := (hints i).filter (fun j => j < i)
\n'''+s[b:]
line="def rowOK (i : Nat) : Bool := WFastRup.rowCheck db candidates opp i\n"
s=s.replace('def rangeOK ',line+'def rangeOK ',1);a=s.index('theorem unsat (p : Nat → Prop)');z=s.index('end '+worker+'Proof',a)
old=s[a:z]
span=re.search(r'\(fun i lo hi => (.+?) i lo \(by omega\)\)',old).group(1)
proof=f'''theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < {base} → W93Rup.Satisfied p (db j)) : False := by
  have earlier : ∀ i j, j ∈ candidates i → j < i := fun _ _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hx := WFastRup.replay hop earlier {base} {last} inputs
    (fun i lo hi => {span} i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
'''
s=s[:a]+proof+s[z:];Path(dest).write_text(s);print('bytes',len(s.encode()))
