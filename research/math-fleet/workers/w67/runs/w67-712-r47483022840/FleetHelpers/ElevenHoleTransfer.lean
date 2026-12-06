import Mathlib

/-! Transfer a bound on ordinary triples for 13-colour restrictions to 16 colours. -/

namespace FleetHelpers.ElevenHoleTransfer

open Finset

variable {α : Type*} [DecidableEq α]

/-- Ordinary triples retained on a given set of colours. -/
def induced (H : Finset (Finset α)) (S : Finset α) := H.filter fun e => e ⊆ S

/-- Summing the ordinary sizes of all single deletions counts each triple once
for each point outside it. -/
theorem deletion_sum (H : Finset (Finset α)) (S : Finset α)
    (uniform : ∀ e ∈ H, e.card = 3) :
    (∑ x ∈ S, (induced H (S.erase x)).card) = (induced H S).card * (S.card - 3) := by
  classical
  let T := induced H S
  have deletion (x : α) : induced H (S.erase x) = T.filter (fun e => x ∉ e) := by
    ext e
    simp only [induced,T,mem_filter]
    constructor
    · rintro ⟨h,sub⟩
      refine ⟨⟨h,sub.trans (erase_subset _ _)⟩,?_⟩
      exact fun hx => (mem_erase.mp (sub hx)).1 rfl
    · rintro ⟨⟨h,sub⟩,outside⟩
      exact ⟨h, fun y hy => mem_erase.mpr ⟨by rintro rfl; exact outside hy,sub hy⟩⟩
  calc
    _ = ∑ x ∈ S, ∑ e ∈ T, (if x ∉ e then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro x _
      rw [deletion]
      exact (sum_boole (R := ℕ) (fun e : Finset α => x ∉ e) T).symm
    _ = ∑ e ∈ T, ∑ x ∈ S, (if x ∉ e then 1 else 0 : ℕ) := sum_comm
    _ = ∑ _e ∈ T, (S.card - 3) := by
      apply sum_congr rfl
      intro e he
      have info : e ∈ H ∧ e ⊆ S := mem_filter.mp he
      rw [sum_boole]
      have eq : S.filter (fun x => x ∉ e) = S \ e := by ext x; simp
      rw [eq,card_sdiff_of_subset info.2,uniform e info.1]
    _ = _ := by simp [T,Nat.mul_comm]

/-- A one-step integral deletion bound, retaining floors through natural-number arithmetic. -/
theorem deletion_bound (H : Finset (Finset α)) (S : Finset α)
    (uniform : ∀ e ∈ H, e.card = 3) (M : ℕ)
    (cap : ∀ x ∈ S, (induced H (S.erase x)).card ≤ M) :
    (induced H S).card * (S.card - 3) ≤ S.card * M := by
  rw [← deletion_sum H S uniform]
  calc
    _ ≤ ∑ _x ∈ S, M := sum_le_sum cap
    _ = _ := by simp [Nat.mul_comm]

theorem cap16_of_cap13 (H : Finset (Finset α)) (S : Finset α)
    (uniform : ∀ e ∈ H, e.card = 3) (size : S.card = 16)
    (cap13 : ∀ U ⊆ S, U.card = 13 → (induced H U).card ≤ 171) :
    (induced H S).card ≤ 333 := by
  have sub14 (U : Finset α) (sub : U ⊆ S) (size : U.card = 14) :
      (induced H U).card ≤ 217 := by
    have bound := deletion_bound H U uniform 171 (fun x hx =>
      cap13 (U.erase x) ((erase_subset x U).trans sub) (by rw [card_erase_of_mem hx,size]))
    rw [size] at bound
    omega
  have sub15 (U : Finset α) (sub : U ⊆ S) (size : U.card = 15) :
      (induced H U).card ≤ 271 := by
    have bound := deletion_bound H U uniform 217 (fun x hx =>
      sub14 (U.erase x) ((erase_subset x U).trans sub) (by rw [card_erase_of_mem hx,size]))
    rw [size] at bound
    omega
  have bound := deletion_bound H S uniform 271 (fun x hx =>
    sub15 (S.erase x) (erase_subset x S) (by rw [card_erase_of_mem hx,size]))
  rw [size] at bound
  omega

theorem fork_tangent (d : ℕ) : 5*d ≤ d.choose 2 + 15 := by
  induction d with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> decide
    · have step : (k+1).choose 2 = k + k.choose 2 := by
        simpa [Nat.add_comm] using (Nat.choose_succ_succ k 1)
      omega

theorem at_most_eleven_holes (d : Fin 16 → ℕ) (h : ℕ)
    (arcs : ∑ i, d i = 91)
    (partition : 334 + (∑ i, (d i).choose 2) + h = 560) : h ≤ 11 := by
  have bound : ∑ i, 5*d i ≤ ∑ i, ((d i).choose 2 + 15) :=
    sum_le_sum (fun i _ => fork_tangent (d i))
  rw [← Finset.mul_sum,arcs,Finset.sum_add_distrib] at bound
  norm_num at bound
  omega

end FleetHelpers.ElevenHoleTransfer
