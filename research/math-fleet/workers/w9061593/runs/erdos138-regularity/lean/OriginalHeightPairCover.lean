import GreedyOriginalCertificateCover

namespace OMA.OriginalChartCover
open Finset Classical

/-- A short list of distinct *actual height pairs* covers every original
marked site except a prescribed remainder. The two anchors of each covered
site belong to its original row, even for non-product marked domains. -/
theorem cover_by_sized_true_height_pairs {X H : Type*} [Fintype H] [Nonempty H]
    (S : Finset X) (row : X → Finset H) {h T u : ℕ}
    (positive : 0 < u) (large : ∀ x ∈ S, h ≤ (row x).card)
    (budget : Fintype.card H * Fintype.card H * u ≤ h * (h - 1) * T) :
    ∃ (pairs : List (H × H)) (exception : Finset X),
      exception ⊆ S ∧ exception.card < T ∧ pairs.length * u ≤ S.card ∧
      (∀ a ∈ pairs, u ≤ (S.filter (fun x => a.1 ∈ row x ∧ a.2 ∈ row x ∧ a.1 ≠ a.2)).card) ∧
      ∀ x ∈ S, x ∈ exception ∨
        ∃ a ∈ pairs, a.1 ∈ row x ∧ a.2 ∈ row x ∧ a.1 ≠ a.2 := by
  classical
  let hit (x : X) (a : H × H) := a.1 ∈ row x ∧ a.2 ∈ row x ∧ a.1 ≠ a.2
  letI (x : X) (a : H × H) : Decidable (hit x a) := Classical.propDecidable _
  have degree (x : X) (hx : x ∈ S) :
      h * (h - 1) ≤ (univ.filter (fun a : H × H => hit x a)).card := by
    have same : univ.filter (fun a : H × H => hit x a) = (row x).offDiag := by
      ext a
      simp [hit, Finset.mem_offDiag]
    rw [same, Finset.offDiag_card]
    have inc := Nat.mul_le_mul (large x hx) (Nat.sub_le_sub_right (large x hx) 1)
    simpa only [Nat.mul_sub, Nat.mul_one] using inc
  exact sized_bounded_true_cover S hit positive (by simpa only [Fintype.card_prod] using budget) degree

/-- A short list of distinct *actual height pairs* covers every original
marked site except a prescribed remainder. The two anchors of each covered
site belong to its original row, even for non-product marked domains. -/
theorem cover_by_true_height_pairs {X H : Type*} [Fintype H] [Nonempty H]
    (S : Finset X) (row : X → Finset H) {h T u : ℕ}
    (positive : 0 < u) (large : ∀ x ∈ S, h ≤ (row x).card)
    (budget : Fintype.card H * Fintype.card H * u ≤ h * (h - 1) * T) :
    ∃ (pairs : List (H × H)) (exception : Finset X),
      exception ⊆ S ∧ exception.card < T ∧ pairs.length * u ≤ S.card ∧
      ∀ x ∈ S, x ∈ exception ∨
        ∃ a ∈ pairs, a.1 ∈ row x ∧ a.2 ∈ row x ∧ a.1 ≠ a.2 := by

  obtain ⟨pairs,R,sub,small,count,_,all⟩ := cover_by_sized_true_height_pairs S row positive large budget
  exact ⟨pairs,R,sub,small,count,all⟩

end OMA.OriginalChartCover
