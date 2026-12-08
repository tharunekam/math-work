module
public import RamseyFactorRigidity
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Fin

public section
namespace Erdos77OrdinaryRank

open Erdos77GaussianPivots Erdos77FactorRigidity

private def pack {K : Type} : (r : Nat) → (Fin r → K) → Vec K r
  | 0,_ => ()
  | r+1,f => (f 0,pack r (fun i => f i.succ))

private theorem dot_pack {K : Type} [Field K] (r : Nat) (f g : Fin r → K) :
    dot r (pack r f) (pack r g)=∑ i, f i*g i := by
  induction r with
  | zero => simp [dot]
  | succ r ih => rw [Fin.sum_univ_succ]; exact congrArg (f 0*g 0 + ·) (ih _ _)

/-- A finite Mathlib coordinate factorization packs into the same field
dot product used by the graph-edit theorem. -/
theorem factor_of_coordinates {V K : Type} [Field K] (M : V → V → K) (r : Nat)
    (F : V → Fin r → K) (B : Fin r → V → K) (h : ∀ x y,M x y=∑ i,F x i*B i y) :
    FactorRankAtMost r M := by
  refine ⟨fun x => pack r (F x),fun y => pack r (fun i => B i y),?_⟩
  intro x y
  rw [dot_pack,h]

end Erdos77OrdinaryRank

#print axioms Erdos77OrdinaryRank.factor_of_coordinates
