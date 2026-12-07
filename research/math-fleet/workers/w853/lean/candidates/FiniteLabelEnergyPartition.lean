import OMAStatements.S_oeis_a085807
import Mathlib.Tactic

open scoped BigOperators
open OMA.S_oeis_a085807

namespace MathFleet.W853

private theorem index_bound {n : ℕ} {f : ℕ → ℕ} (hf : f 0 = 0)
    (h : Set.MapsTo f (Set.Ico 1 n) (Set.Ico 1 n)) (i : Fin n) : f i.val < n := by
  have bound := i.isLt
  by_cases hi : i.val = 0
  · rw [hi, hf]
    omega
  · exact (h (show i.val ∈ Set.Ico 1 n from ⟨by omega, i.isLt⟩)).2

private theorem label_perm (n : ℕ) (f : ℕ → ℕ) (hf : f 0 = 0)
    (h : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
    ∃ p : Equiv.Perm (Fin n), ∀ i : Fin n, (p i).val = f i.val := by
  let g (i : Fin n) : Fin n := ⟨f i.val, index_bound hf h.mapsTo i⟩
  have inj : Function.Injective g := by
    intro i j he
    have eq : f i.val = f j.val := congrArg Fin.val he
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · exact Fin.ext (hi.trans hj.symm)
      · have hj' := (h.mapsTo (show j.val ∈ Set.Ico 1 n from ⟨by omega, j.isLt⟩)).1
        rw [hi, hf] at eq
        omega
    · have hi' : i.val ∈ Set.Ico 1 n := ⟨by omega, i.isLt⟩
      by_cases hj : j.val = 0
      · have pos := (h.mapsTo hi').1
        rw [hj, hf] at eq
        omega
      · exact Fin.ext (h.injOn hi' (show j.val ∈ Set.Ico 1 n from ⟨by omega, j.isLt⟩) eq)
  exact ⟨Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩, fun _ => rfl⟩

private theorem energy_identity {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, (((p i).val : ℤ) - i.val) ^ 2) =
      2 * ((∑ i : Fin n, (i.val : ℤ) ^ 2) - ∑ i : Fin n, (i.val : ℤ) * (p i).val) := by
  have permuted : (∑ i : Fin n, ((p i).val : ℤ) ^ 2) = ∑ i : Fin n, (i.val : ℤ) ^ 2 :=
    p.sum_comp (fun i : Fin n => (i.val : ℤ) ^ 2)
  have expand (i : Fin n) :
      (((p i).val : ℤ) - i.val) ^ 2 =
        ((p i).val : ℤ) ^ 2 + (i.val : ℤ) ^ 2 - 2 * ((i.val : ℤ) * (p i).val) := by ring
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, permuted]
  ring

/-- Every labeling admitted by the registered conjecture gives one finite permutation.
The identity gives the original matrix. Every other labeling has positive even energy. -/
theorem finite_label_energy_partition :
    ∀ (n : ℕ) (f : ℕ → ℕ), f 0 = 0 →
    Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    ∃ p : Equiv.Perm (Fin n), (∀ i : Fin n, (p i).val = f i.val) ∧
      (((∀ i : Fin n, p i = i) ∧ toeplitzMatrix n f = toeplitzMatrix n id) ∨
        ∃ k : ℤ, 0 < k ∧ (∑ i : Fin n, (((p i).val : ℤ) - (i.val : ℤ)) ^ 2) = 2 * k) := by
  classical
  intro n f hf h
  obtain ⟨p, hp⟩ := label_perm n f hf h
  refine ⟨p, hp, ?_⟩
  by_cases fixed : ∀ i : Fin n, p i = i
  · refine Or.inl ⟨fixed, ?_⟩
    funext i j
    let d := Int.natAbs ((i.val : ℤ) - (j.val : ℤ))
    have hi := i.isLt
    have hj := j.isLt
    have hd : d < n := by
      dsimp [d]
      rcases Int.natAbs_eq ((i.val : ℤ) - (j.val : ℤ)) with e | e <;> omega
    have eq := hp (⟨d, hd⟩ : Fin n)
    rw [fixed] at eq
    change (f d : ℤ) = (d : ℤ)
    exact_mod_cast eq.symm
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp fixed
    have ne : ((p j).val : ℤ) ≠ (j.val : ℤ) := by
      intro eq
      apply hj
      apply Fin.ext
      exact_mod_cast eq
    have pos : 0 < (((p j).val : ℤ) - (j.val : ℤ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    have bound : (((p j).val : ℤ) - (j.val : ℤ)) ^ 2 ≤
        ∑ i : Fin n, (((p i).val : ℤ) - (i.val : ℤ)) ^ 2 :=
      Finset.single_le_sum (fun (i : Fin n) _ => sq_nonneg (((p i).val : ℤ) - (i.val : ℤ))) (Finset.mem_univ j)
    refine Or.inr ⟨_, ?_, energy_identity p⟩
    have he := energy_identity p
    omega

end MathFleet.W853
