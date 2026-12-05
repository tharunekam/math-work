import Mathlib

/-! Counts all subsets of the active directions by transporting each fixed
difference set through a permutation of the vertex space. A fiber that
shatters no pair has at most one more member than there are directions. -/

open scoped BigOperators
open Finset

namespace MathFleet.W58.SubcubeCount

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

theorem card_le_of_no_pair (F : Finset (Finset I))
    (hf : ∀ i j : I, i ≠ j → ¬ F.Shatters {i, j}) :
    F.card ≤ Fintype.card I + 1 := by
  classical
  let singles : Finset (Finset I) := Finset.univ.image (fun i : I => {i})
  have sub : F.shatterer ⊆ insert ∅ singles := by
    intro s hs
    obtain h | ⟨i, hi⟩ := s.eq_empty_or_nonempty
    · simp [h]
    · have eq : s = {i} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hji
          apply hf j i hji
          apply (Finset.mem_shatterer.mp hs).mono_right
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hj
          · exact hi
        · rintro rfl
          exact hi
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ _, eq.symm⟩
  have hsing : singles.card ≤ Fintype.card I := by
    simpa [singles] using
      (Finset.card_image_le (s := (Finset.univ : Finset I))
          (f := fun i : I => ({i} : Finset I)))
  have h := (F.card_le_card_shatterer).trans (Finset.card_le_card sub)
  have hinsert := Finset.card_insert_le (∅ : Finset I) singles
  omega

def fiber (active : V → Finset I) (shift : Finset I → Equiv.Perm V) (y : V) :
    Finset (Finset I) :=
  Finset.univ.filter (fun b => b ⊆ active (shift b y))

theorem exponential_moment (active : V → Finset I) (shift : Finset I → Equiv.Perm V)
    (hf : ∀ y i j, i ≠ j → ¬ (fiber active shift y).Shatters {i,j}) :
    (∑ x : V, 2 ^ (active x).card) ≤ Fintype.card V * (Fintype.card I + 1) := by
  classical
  have row (x : V) :
      (∑ b : Finset I, if b ⊆ active x then 1 else 0) = 2 ^ (active x).card := by
    have h : (Finset.univ.filter (fun b : Finset I => b ⊆ active x)) = (active x).powerset := by
      ext b
      simp
    rw [← Finset.card_filter, h, Finset.card_powerset]
  have transport (b : Finset I) :
      (∑ y : V, if b ⊆ active (shift b y) then 1 else 0) =
        ∑ x : V, if b ⊆ active x then 1 else 0 :=
    Equiv.sum_comp (shift b) (fun x => if b ⊆ active x then (1 : ℕ) else 0)
  calc
    (∑ x : V, 2 ^ (active x).card) = ∑ x : V, ∑ b : Finset I, if b ⊆ active x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact (row x).symm
    _ = ∑ b : Finset I, ∑ x : V, if b ⊆ active x then 1 else 0 := Finset.sum_comm
    _ = ∑ b : Finset I, ∑ y : V, if b ⊆ active (shift b y) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      exact (transport b).symm
    _ = ∑ y : V, ∑ b : Finset I, if b ⊆ active (shift b y) then 1 else 0 := Finset.sum_comm
    _ = ∑ y : V, (fiber active shift y).card := by
      simp only [fiber, Finset.card_filter]
    _ ≤ ∑ _ : V, (Fintype.card I + 1) :=
      Finset.sum_le_sum (fun y _ => card_le_of_no_pair _ (hf y))
    _ = _ := by simp

theorem dyadic_secant (h d : ℕ) :
    2^h * d + 2^h ≤ 2^d + 2^h * h := by
  by_cases hd : d < h
  · have hmul := Nat.mul_le_mul_left (2^h) (show d+1 ≤ h by omega)
    nlinarith only [hmul, Nat.zero_le (2^d)]
  · obtain ⟨k, hk⟩ : ∃ k, d = h + k := ⟨d-h, by omega⟩
    subst d
    have aux (t : ℕ) : t+1 ≤ 2^t := by
      induction t with
      | zero => decide
      | succ t ih => rw [pow_succ]; omega
    have hmul := Nat.mul_le_mul_left (2^h) (aux k)
    rw [pow_add]
    nlinarith only [hmul]

theorem degree_sum (active : V → Finset I) (shift : Finset I → Equiv.Perm V)
    (hf : ∀ y i j, i ≠ j → ¬ (fiber active shift y).Shatters {i,j})
    (h r : ℕ) (hr : Fintype.card I + 1 = 2^h + r) :
    2^h * (∑ x, (active x).card) ≤ Fintype.card V * (2^h * h + r) := by
  have hm := exponential_moment active shift hf
  rw [hr] at hm
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun x _ => dyadic_secant h (active x).card)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  nlinarith only [hs, hm]

#print axioms card_le_of_no_pair
#print axioms exponential_moment
#print axioms dyadic_secant
#print axioms degree_sum

end MathFleet.W58.SubcubeCount
