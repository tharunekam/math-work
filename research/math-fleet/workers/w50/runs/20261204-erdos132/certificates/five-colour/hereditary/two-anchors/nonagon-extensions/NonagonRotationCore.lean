module
prelude
public import NonagonCandidateGraph
public section

namespace Erdos132.NonagonCandidateGraph
def shift (a b : Fin 9) : Fin 9 := ⟨(b.val+9-a.val)%9,Nat.mod_lt _ (by decide)⟩
theorem shift_mul : ∀a b : Fin 9,mul (root a) (root (shift a b))=root b := by decide +kernel
theorem shift_self : ∀a : Fin 9,shift a a=0 := by decide
theorem shift_injective : ∀a b c : Fin 9,shift a b=shift a c → b=c := by decide
theorem rotate_all : ∀ a : Fin 9, (vertices++candidates.toList).all (fun v=>
    (vertices++candidates.toList).contains (mul (root a) v))=true := by decide +kernel
theorem vertex_list : vertices=List.ofFn root := by decide
theorem candidate_list : candidates.toList=List.ofFn candidate := by decide
def pairList (i j : Fin 28) : List Z9 := base++hit i++hit j++[sq (candidate i) (candidate j)]
theorem pair_nodup : ∀i j : Fin 28,(pairList i j).eraseDups.Nodup := by decide +kernel
end Erdos132.NonagonCandidateGraph
#print axioms Erdos132.NonagonCandidateGraph.shift_mul
#print axioms Erdos132.NonagonCandidateGraph.shift_injective
#print axioms Erdos132.NonagonCandidateGraph.rotate_all
#print axioms Erdos132.NonagonCandidateGraph.pair_nodup
