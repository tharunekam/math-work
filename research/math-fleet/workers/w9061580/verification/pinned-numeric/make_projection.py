from pathlib import Path
from subprocess import check_output
w=Path("/tmp/w9061580")
repo=Path("/workspaces/math-work")
worker=repo/"research/math-fleet/workers/w9061580"
target="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1"
source=(worker/"proofs"/(target+".lean")).read_text()
assert source.splitlines()[0]=="import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1"
parent="namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1\ndef H1 : Prop :=\n  let I := Fin 15\n  let E := I × I\n  ∀ h : I → I → I → Bool,\n  let C (s : Bool) (n : ℕ) (a : I) (p : E) := ∃ f : ℕ → I,\n    f 0 = a ∧ f (n-2) = p.1 ∧ f (n-1) = p.2 ∧\n    (∀ i, i+1 < n → f i < f (i+1)) ∧ ∀ i, i+2 < n → h (f i) (f (i+1)) (f (i+2)) = s\n  let K := ∀ a b c d, a < b → b < c → c < d →\n    (h a b c = h a b d ∧ h a b d = h a c d) ∨\n    (h a b c = h a b d ∧ h a c d = h b c d) ∨\n    (h a b d = h a c d ∧ h a c d = h b c d)\n  let M (n m : ℕ) := ∀ a p q, C true n a p → C false m a q → p.2 ≠ q.2\n  K → (¬ ∃ a p, C true 5 a p) → M 4 4 → ∃ a p, C false 5 a p\n\n\nend OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1\n"
body=source[source.index("\n")+1:].replace("(lt_trans ", "(Fin.lt_trans ")
code="import Std\n"+parent.replace("ℕ","Nat")+body
(w/"Projection.lean").write_text(code+"\n#print axioms OMA.solution\n")
q=code.index("set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate theorem frontier_empty")
(w/"NumericEval.lean").write_text(code[:q]+"""
#print axioms Fleet107.target_of_invalid_base
#print axioms Fleet107.unsat_of_tree
#eval let c := Fleet107.treeResult Fleet107.parentDictionary Fleet107.proofBlocks Fleet107.base 25141; (c.pos, c.neg)
""")
