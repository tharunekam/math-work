import OMAStatements.S_oeis_a085807

open scoped BigOperators

namespace MathFleet.W853

private theorem one_step_square (t : ℕ) : 3*t ≤ t^2+2 := by
  cases t with
  | zero => decide
  | succ t =>
    cases t with
    | zero => decide
    | succ t => nlinarith [Nat.zero_le t, Nat.zero_le (t*t)]

private theorem count_crossings (a b M : ℕ) (hb : b ≤ M) :
    (∑ k ∈ Finset.range M, if a ≤ k ∧ k < b then (1 : ℕ) else 0) = b-a := by
  classical
  have hs : (Finset.range M).filter (fun k => a ≤ k ∧ k < b) = Finset.Ico a b := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  calc
    _ = ∑ k ∈ (Finset.range M).filter (fun k => a ≤ k ∧ k < b), (1 : ℕ) := by
      rw [Finset.sum_filter]
    _ = _ := by rw [hs]; simp

theorem indecomposable_energy_bound (m : ℕ) (hm : 2 ≤ m) (p : Equiv.Perm (Fin m))
    (hcross : ∀ k : ℕ, k < m-1 → ∃ i : Fin m, i.val ≤ k ∧ k < (p i).val) :
    4*m ≤ (∑ i : Fin m, (((p i).val - i.val) + (i.val - (p i).val))^2) + 6 := by
  classical
  let up (i : Fin m) := (p i).val - i.val
  let down (i : Fin m) := i.val - (p i).val
  let cross (i : Fin m) (k : ℕ) := if i.val ≤ k ∧ k < (p i).val then (1 : ℕ) else 0
  have hcut (k : ℕ) (hk : k ∈ Finset.range (m-1)) :
      1 ≤ ∑ i : Fin m, cross i k := by
    obtain ⟨i, hi⟩ := hcross k (Finset.mem_range.mp hk)
    calc
      1 = cross i k := by simp [cross, hi]
      _ ≤ _ := Finset.single_le_sum (f := fun j : Fin m => cross j k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hu : m-1 ≤ ∑ i : Fin m, up i := by
    calc
      m-1 = ∑ k ∈ Finset.range (m-1), (1 : ℕ) := by simp
      _ ≤ ∑ k ∈ Finset.range (m-1), ∑ i : Fin m, cross i k := Finset.sum_le_sum hcut
      _ = ∑ i : Fin m, ∑ k ∈ Finset.range (m-1), cross i k := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact count_crossings _ _ _ (by have h := (p i).isLt; omega)
  have hbal : (∑ i : Fin m, up i) + (∑ i : Fin m, i.val) =
      (∑ i : Fin m, down i) + (∑ i : Fin m, (p i).val) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [up, down]
    omega
  have hp := p.sum_comp (fun i : Fin m => i.val)
  change (∑ i : Fin m, (p i).val) = (∑ i : Fin m, i.val) at hp
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin m) _ => one_step_square (up i + down i))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  change 4*m ≤ (∑ i : Fin m, (up i + down i)^2) + 6
  omega

end MathFleet.W853
