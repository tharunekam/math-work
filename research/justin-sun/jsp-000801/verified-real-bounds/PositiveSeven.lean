module
public import Positive7Tree
public import Sextuple
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! A new Lean certificate for Arévalo's prior seven-positive theorem. -/
@[expose] public section
namespace JSP801.PositiveSeven
open Finset
set_option maxHeartbeats 1000000

theorem four_coefficients {a b c d u v w s : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (free : ¬ FourCollision a b c d)
    (hu : u = -1 ∨ u = 0 ∨ u = 1) (hv : v = -1 ∨ v = 0 ∨ v = 1)
    (hw : w = -1 ∨ w = 0 ∨ w = 1) (hs : s = -1 ∨ s = 0 ∨ s = 1)
    (eq : u*a + v*b + w*c + s*d = 0) : u=0 ∧ v=0 ∧ w=0 ∧ s=0 := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inl (by omega))))
  · omega
  · exact False.elim (free (Or.inl (by omega)))
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inl (by omega)))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inl (by omega)))))
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inl (by omega)))
  · omega
  · exact False.elim (free (Or.inr (Or.inl (by omega))))
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
  · omega
  · omega

theorem independent_four {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (free : ¬ FourCollision a b c d) : SignedIndependent ![a,b,c,d] := by
  intro z hz eq i
  have sum : z 0*a + z 1*b + z 2*c + z 3*d = 0 := by simpa [Fin.sum_univ_succ,add_assoc] using eq
  have h := four_coefficients p ab bc cd free (hz 0) (hz 1) (hz 2) (hz 3) sum
  fin_cases i <;> simp_all

theorem seven_positive {A : Finset ℤ} (card : A.card = 7) (positive : ∀ a ∈ A, 0<a) :
    ∃ B ⊆ A, B.card = 4 ∧ AddDissociated (B : Set ℤ) := by
  classical
  let x := A.orderEmbOfFin card
  have mem (i) : x i ∈ A := A.orderEmbOfFin_mem card i
  have ord : Ordered x := ⟨positive _ (mem 0),x.strictMono (by decide),x.strictMono (by decide),
    x.strictMono (by decide),x.strictMono (by decide),x.strictMono (by decide),x.strictMono (by decide)⟩
  by_contra fail
  apply ordered_not_everyFourCollides x ord
  intro i j k l ij jk kl
  by_contra free
  let f : Fin 4 → ℤ := ![x i,x j,x k,x l]
  have hf : SignedIndependent f := independent_four (positive _ (mem i))
    (x.strictMono ij) (x.strictMono jk) (x.strictMono kl) free
  obtain ⟨hd,hc⟩ := hf.dissociated_image
  apply fail
  refine ⟨univ.image f,?_,?_,hd⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    fin_cases z <;> simp [f] <;> apply mem
  · simpa only [Fintype.card_fin] using hc

theorem at_least_seven_positive {A : Finset ℤ} (card : 7 ≤ A.card) (positive : ∀ a ∈ A, 0<a) :
    ∃ B ⊆ A, B.card = 4 ∧ AddDissociated (B : Set ℤ) := by
  obtain ⟨C,sub,cC⟩ := Finset.exists_subset_card_eq card
  obtain ⟨B,hB,hc,hd⟩ := seven_positive cC fun a ha ↦ positive a (sub ha)
  exact ⟨B,hB.trans sub,hc,hd⟩

#print axioms seven_positive
#print axioms at_least_seven_positive
end JSP801.PositiveSeven
