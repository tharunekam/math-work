import GlobalEdgeDistance
import SquareEdgeDistance

/-! Canonical square specialization for the total number of missing directed
edges. Every off-diagonal class and every fiber position is included. -/
namespace Ramsey552.SquareGlobalDistance
open Lean.Grind PrincipalColors FiniteGroupImages AffineTranslation DisruptedEdges FamilyUnion

theorem uncovered (h K:Nat) (two:2≤h):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (A:Type) [IntModule A] (N:Numbering A (k+1))
      (rows:Fin (k+1)→Morphism A) (L r s:Fin (k+1)→A) (G:Fin ((k+1)^2)→Fin ((k+1)^2)→Prop),
      Std.Symm G → Std.Irrefl G → ¬LiteralFour.HasFour G →
      (h-1)^2*((k+1)*(k*(k+1)))≤h^2*sum (List.finRange (k+1)) (lost N
        (translate (fun a j=>(rows a).fn (L j)) r s) G (SquareEdgeDistance.place N) (fun i j=>i≠j))
         +h*(k+1)*(5*(k+1)):=by
  obtain ⟨k,big,tk,even,all⟩:=GlobalEdgeDistance.uncovered 0 0 0 h K two
  refine ⟨k,big,tk,even,?_⟩
  intro A _ N rows L r s G sym irr free
  have upper:(k+1)^2<(k+3)^2:=by simpa only [Nat.pow_two] using Nat.mul_self_lt_mul_self (show k+1<k+3 by omega)
  apply all ((k+1)^2) (k+1) (k+1) A N (by simp) (by simpa using upper)
    (by simp [Nat.pow_two]) (by simp) (by omega) (by omega) rows L r s (fun i j=>i≠j) G
    (SquareEdgeDistance.place N) sym irr free (SquareEdgeDistance.injective N)
  intro i
  rw [SubsetColor.other_count]
  omega

#print axioms uncovered
end Ramsey552.SquareGlobalDistance
