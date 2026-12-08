import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos77SaturatedLift

/-- Integer lift through the surviving trace coordinates after eliminating the last
coordinate using the zero-sum congruence. -/
def candidate {V I : Type*} [Fintype I] (x : Matrix V I ℤ) : Matrix V V ℤ :=
  x * Matrix.of (fun i v => -(x v i+∑ j,x v j))

theorem entry {V I : Type*} [Fintype I] (x : Matrix V I ℤ) (u v : V) :
    candidate x u v = -((∑ i,x u i*x v i)+(∑ i,x u i)*(∑ j,x v j)) := by
  simp only [candidate,Matrix.mul_apply,Matrix.of_apply,mul_neg,mul_add,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul]

theorem candidate_symmetric {V I : Type*} [Fintype I] (x : Matrix V I ℤ) :
    (candidate x).transpose=candidate x := by
  ext u v
  change candidate x v u=candidate x u v
  simp only [entry,mul_comm]

theorem width {V I K : Type*} [Fintype V] [Fintype I] [Field K]
    (x : Matrix V I ℤ) : ((candidate x).map (Int.castRingHom K)).rank≤Fintype.card I := by
  rw [candidate,Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem residue {V I : Type*} [Fintype I] (m : ℕ) (x : Matrix V I ℤ)
    (last : V → ZMod m) (M : Matrix V V (ZMod m))
    (hzero : ∀ v,last v= -(∑ i,(x v i : ZMod m)))
    (hpair : ∀ u v,M u v= -((∑ i,(x u i : ZMod m)*(x v i : ZMod m))+last u*last v)) :
    (candidate x).map (Int.castRingHom (ZMod m))=M := by
  ext u v
  change ((candidate x u v : ℤ) : ZMod m)=M u v
  rw [entry,hpair,hzero u,hzero v]
  push_cast
  ring

end Erdos77SaturatedLift
#print axioms Erdos77SaturatedLift.entry
#print axioms Erdos77SaturatedLift.candidate_symmetric
#print axioms Erdos77SaturatedLift.width
#print axioms Erdos77SaturatedLift.residue
