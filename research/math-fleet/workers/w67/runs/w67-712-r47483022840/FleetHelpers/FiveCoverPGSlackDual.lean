import Mathlib

/-! Necessary slack pruning for exact weighted set-cover duals.
The weight-cover inequality is a premise, supplied by the verified
FiveCoverPGWeightedDual.weighted_cover proof's incidence summation
before replacing individual loads by the uniform bound.
No geometric roster completeness is claimed here. -/
namespace FleetHelpers.FiveCoverPGSlackDual

theorem selected_load_bound {β : Type*} [DecidableEq β]
    (S : Finset β) (load : β → ℕ) (W B b : ℕ) (t : β)
    (ht : t ∈ S) (hcard : S.card ≤ b + 1)
    (hbound : ∀ x ∈ S, load x ≤ B)
    (htotal : W ≤ ∑ x ∈ S, load x) :
    W ≤ b * B + load t := by
  have he := Finset.card_erase_of_mem ht
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨t, ht⟩
  have hc : (S.erase t).card ≤ b := by omega
  have hs : (∑ x ∈ S.erase t, load x) ≤ b * B := by
    calc
      _ ≤ ∑ _x ∈ S.erase t, B :=
        Finset.sum_le_sum (fun x hx => hbound x (Finset.mem_of_mem_erase hx))
      _ = (S.erase t).card * B := by simp
      _ ≤ b * B := Nat.mul_le_mul_right B hc
  calc
    W ≤ ∑ x ∈ S, load x := htotal
    _ = (∑ x ∈ S.erase t, load x) + load t :=
      (Finset.sum_erase_add S load ht).symm
    _ ≤ b * B + load t := Nat.add_le_add_right hs _

theorem selected_load_slack {β : Type*} [DecidableEq β]
    (S : Finset β) (load : β → ℕ) (W B b gap : ℕ) (t : β)
    (ht : t ∈ S) (hcard : S.card ≤ b + 1)
    (hbound : ∀ x ∈ S, load x ≤ B)
    (htotal : W ≤ ∑ x ∈ S, load x)
    (hgap : W + gap = (b + 1) * B) :
    B ≤ gap + load t := by
  have hs := selected_load_bound S load W B b t ht hcard hbound htotal
  rw [Nat.add_mul, Nat.one_mul] at hgap
  omega

theorem slack_filter_cover {α β : Type*} [DecidableEq β]
    (rows : Finset α) (options S : Finset β) (hit : α → β → Prop)
    (load : β → ℕ) (W B b gap : ℕ)
    (hsub : S ⊆ options) (hcard : S.card ≤ b + 1)
    (hbound : ∀ x ∈ S, load x ≤ B)
    (htotal : W ≤ ∑ x ∈ S, load x)
    (hgap : W + gap = (b + 1) * B)
    (hcover : ∀ q ∈ rows, ∃ t ∈ S, hit q t) :
    ∀ q ∈ rows, ∃ t ∈ options.filter (fun t => B ≤ gap + load t), hit q t := by
  intro q hq
  obtain ⟨t, ht, hh⟩ := hcover q hq
  exact ⟨t, Finset.mem_filter.mpr ⟨hsub ht,
    selected_load_slack S load W B b gap t ht hcard hbound htotal hgap⟩, hh⟩

end FleetHelpers.FiveCoverPGSlackDual
