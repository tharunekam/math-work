from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from emit_dpll_kernel import lit,lean_list,origins
geom=origins()
head="""import SparseCore

namespace Green17Bridge.FrontierSix.Reduced
open Green17Bridge.Sparse

def inverse (l : Literal Nat) : Literal Nat := (l.1, !l.2)

def validRows (guard : List (Literal Nat)) (l : Literal Nat) (rows : List Origin) : Bool :=
  rows.all (Origin.valid (inverse l :: guard)) &&
    RUP.replay (formula rows).clauses [([], (List.range rows.length).map (fun n => n + 1))]

theorem consequence (guard : List (Literal Nat)) (l : Literal Nat) (rows : List Origin)
    (checked : validRows guard l rows = true) (f : Nat → Bool)
    (hs : counterexampleCNF.eval f = true) (hg : MatchesCube f guard) : f l.1 = l.2 := by
  apply Classical.byContradiction
  intro different
  have hne : f l.1 = !l.2 := by
    cases hx : f l.1 <;> cases hy : l.2 <;> simp_all
  have hmatch : MatchesCube f (inverse l :: guard) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | old
    · exact hne
    · exact hg a old
  have h := Bool.and_eq_true_iff.mp checked
  exact exclude rows (inverse l :: guard) [([], (List.range rows.length).map (fun n => n + 1))]
    h.1 h.2 f hs hmatch

abbrev Ticket := Literal Nat × List Origin

def validCover (full guard : List (Literal Nat)) (tickets : List Ticket) : Bool :=
  full.all (fun l => guard.contains l || tickets.any (fun t => t.1 == l && validRows guard t.1 t.2))

theorem extend (full guard : List (Literal Nat)) (tickets : List Ticket)
    (checked : validCover full guard tickets = true) (f : Nat → Bool)
    (hs : counterexampleCNF.eval f = true) (hg : MatchesCube f guard) : MatchesCube f full := by
  intro l hl
  have hp := List.all_eq_true.mp checked l hl
  rcases Bool.or_eq_true_iff.mp hp with inside | proof
  · apply hg
    simpa using inside
  · obtain ⟨t, _, h⟩ := List.any_eq_true.mp proof
    obtain ⟨he, hr⟩ := Bool.and_eq_true_iff.mp h
    have eq : t.1 = l := by simpa using he
    simpa only [eq] using consequence guard t.1 t.2 hr f hs hg

set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""
cases=json.loads((D/'generalized-original-guards.json').read_text())
out=[head]
for c in cases:
 name='parent' if c['case']=='parent' else 'child'
 out+=[f"def {name}Full : List (Literal Nat) := {lean_list(map(lit,c['original']))}\n",
       f"def {name}Guard : List (Literal Nat) := {lean_list(map(lit,c['reduced']))}\n"]
 tickets=[]
 for ref,hints in c['verified_missing'].items():
  l=int(ref); cube=c['reduced']+[-l]; data=geom+[('.guard '+lit(v),[v]) for v in cube]
  tickets.append(f"({lit(l)}, {lean_list(data[h-1][0] for h in hints)})")
 out.append(f"private def {name}Tickets : List Ticket := {lean_list(tickets)}\n")
 out.append(f"""theorem {name}_guard_implies_original (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f {name}Guard) : MatchesCube f {name}Full :=
  extend {name}Full {name}Guard {name}Tickets (by decide +kernel) f hs hg
#print axioms {name}_guard_implies_original
""")
out.append('end Green17Bridge.FrontierSix.Reduced\n')
(D.parent/'kernel/Frontier6Generalization.lean').write_text('\n'.join(out))
