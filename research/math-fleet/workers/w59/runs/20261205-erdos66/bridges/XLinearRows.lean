import BooleanRowDual
import DyadicCount
import DyadicEnvelope
import WitnessRows

/-! Interpret the parity-tight binary row system as the registered ordered
representation count above a finite frozen prefix. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.FrozenRows

def coefficient (F : Finset ℕ) (s j : ℕ) : ℤ :=
  if j ≤ s ∧ s-j ∈ F then 1 else 0

def oldCount (F : Finset ℕ) (n : ℕ) : ℕ :=
  (F.filter fun a => a ≤ n ∧ n-a ∈ F).card

def lower (n old : ℕ) : ℤ :=
  let k := (n+1).log2
  let radius := 2*(Nat.sqrt (k-1)+1)
  (((2*k : ℕ):ℤ) - (radius:ℤ) - (old:ℤ) + 1)/2

def upper (n old : ℕ) : ℤ :=
  let k := (n+1).log2
  let radius := 2*(Nat.sqrt (k-1)+1)
  (((2*k+radius : ℕ):ℤ) - (old:ℤ))/2

theorem bounds_of_row {n r old : ℕ} {z : ℤ}
    (he : (r:ℤ) = old+2*z) (hr : dyadicRow n r) :
    lower n old ≤ z ∧ z ≤ upper n old := by
  unfold dyadicRow at hr
  rcases hr with ⟨h₁,h₂⟩
  unfold lower upper
  simp only [Nat.log2_eq_log_two]
  omega

private theorem frozen_mem {A : Set ℕ} {F : Finset ℕ} {H a : ℕ}
    (hF : A ∩ Set.Iio H = (F : Set ℕ)) (ha : a<H) : a∈A ↔ a∈F := by
  have h : a∈A ∩ Set.Iio H ↔ a∈F := by simp only [hF,Finset.mem_coe]
  exact ⟨fun hx => h.mp ⟨hx,ha⟩,fun hx => (h.mpr hx).1⟩

private theorem offset_dot (A : Set ℕ) (F : Finset ℕ) {H L : ℕ} (s : Fin L)
    (hLH : L ≤ H) (hF : A ∩ Set.Iio H = (F : Set ℕ)) :
    ((offsetHits A H s.val).card : ℤ) =
      BooleanRowDual.dot (fun j : Fin L => coefficient F s.val j.val)
        (fun j : Fin L => decide (H+j.val ∈ A)) := by
  classical
  let J := (univ : Finset (Fin L)).filter fun j =>
    (j.val ≤ s.val ∧ s.val-j.val ∈ F) ∧ H+j.val∈A
  have mem (j : ℕ) :
      j ∈ offsetHits A H s.val ↔ j≤s.val ∧ H+j∈A ∧ s.val-j∈A := by
    simp only [offsetHits,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  have heq : (offsetHits A H s.val).card = J.card := by
    refine Finset.card_bij (fun j hj => (⟨j,((mem j).mp hj).1.trans_lt s.isLt⟩ : Fin L)) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hle,hnew,hold⟩ := (mem j).mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hle,(frozen_mem hF ((Nat.sub_le _ _).trans_lt (s.isLt.trans_le hLH))).mp hold⟩,hnew⟩
    · intro i _ j _ he
      exact congrArg Fin.val he
    · intro j hj
      obtain ⟨_,⟨hle,hold⟩,hnew⟩ := Finset.mem_filter.mp hj
      refine ⟨j.val,(mem _).mpr ⟨hle,hnew,?_⟩,Fin.ext rfl⟩
      exact (frozen_mem hF ((Nat.sub_le _ _).trans_lt (s.isLt.trans_le hLH))).mpr hold
  rw [heq]
  unfold J BooleanRowDual.dot
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hp : j.val ≤ s.val ∧ s.val-j.val ∈ F
  · by_cases ha : H+j.val∈A <;> simp [coefficient,BooleanRowDual.bit,hp,ha]
  · simp [coefficient,hp]

/-- All rows of one extension produce a single feasible Boolean vector.
The same new bits enter every row. -/
theorem feasible_of_extension (F : Finset ℕ) {A : Set ℕ} {H L : ℕ}
    (hLH : L ≤ H) (hF : A ∩ Set.Iio H = (F : Set ℕ))
    (hrow : ∀ s : Fin L, dyadicRow (H+s.val) (sumRep A (H+s.val))) :
    ∃ x : Fin L → Bool, BooleanRowDual.Feasible
      (fun s j : Fin L => coefficient F s.val j.val)
      (fun s : Fin L => lower (H+s.val) (oldCount F (H+s.val)))
      (fun s : Fin L => upper (H+s.val) (oldCount F (H+s.val))) x := by
  classical
  refine ⟨fun j => decide (H+j.val∈A),?_⟩
  intro s
  have he := sumRep_dyadic_offset A H s.val (s.isLt.trans_le hLH)
  rw [hF,sumRep_finset_row] at he
  refine bounds_of_row ?_ (hrow s)
  calc
    _ = (oldCount F (H+s.val) : ℤ) + 2*((offsetHits A H s.val).card:ℤ) := by
      unfold oldCount
      exact_mod_cast he
    _ = _ := by rw [offset_dot A F s hLH hF]

end Erdos66Certificates.FrozenRows

#print axioms Erdos66Certificates.FrozenRows.bounds_of_row
#print axioms Erdos66Certificates.FrozenRows.feasible_of_extension
