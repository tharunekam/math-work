import Mathlib

namespace FleetHelpers.CentreRestriction
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def eraseVertex (F : Finset (Finset V)) (v : V) := F.filter (fun T => v ∉ T)

/-- Count all single deletions from a uniform family. -/
theorem total (F : Finset (Finset V)) (r : ℕ) (hu : ∀ T ∈ F, T.card = r) :
    ∑ v : V, (eraseVertex F v).card = F.card * (Fintype.card V-r) := by
  classical
  simp_rw [eraseVertex, Finset.card_filter]
  rw [Finset.sum_comm]
  have term (T : Finset V) (hT : T ∈ F) :
      (∑ v : V, if v ∉ T then 1 else 0 : ℕ) = Fintype.card V-r := by
    rw [← Finset.card_filter]
    have eq : (univ : Finset V).filter (fun v => v ∉ T) = univ \ T := by ext v; simp
    rw [eq, Finset.card_sdiff_of_subset (subset_univ T), card_univ, hu T hT]
  rw [Finset.sum_congr rfl term]
  simp

/-- Deleting the centre, a marked neighbour, or any other point may have three different caps. -/
theorem transfer (F : Finset (Finset V)) (r : ℕ) (z : V) (S : Finset V)
    (hz : z ∉ S) (hu : ∀ T ∈ F, T.card = r) (centre lo hi : ℕ)
    (hc : (eraseVertex F z).card ≤ centre)
    (hs : ∀ v ∈ S, (eraseVertex F v).card ≤ lo)
    (ho : ∀ v : V, v ≠ z → v ∉ S → (eraseVertex F v).card ≤ hi) :
    F.card * (Fintype.card V-r) ≤ centre + S.card*lo + (Fintype.card V-1-S.card)*hi := by
  classical
  let U := (univ : Finset V).erase z
  have sub : S ⊆ U := by
    intro v hv
    exact mem_erase.mpr ⟨fun e => hz (e ▸ hv), mem_univ _⟩
  have split : (∑ v ∈ U, (eraseVertex F v).card) =
      (∑ v ∈ S, (eraseVertex F v).card) + ∑ v ∈ U \ S, (eraseVertex F v).card :=
    by
      have dis : Disjoint S (U \ S) := Finset.disjoint_left.mpr (fun _ hv h => (mem_sdiff.mp h).2 hv)
      have parts : S ∪ (U \ S) = U := by
        ext v
        simp only [mem_union, mem_sdiff]
        exact ⟨fun h => h.elim (fun hx => sub hx) And.left, fun h => by by_cases a : v ∈ S <;> tauto⟩
      rw [←Finset.sum_union dis, parts]
  have a : (∑ v ∈ S, (eraseVertex F v).card) ≤ S.card*lo := by
    simpa using (Finset.sum_le_sum hs)
  have b : (∑ v ∈ U \ S, (eraseVertex F v).card) ≤ (U \ S).card*hi := by
    apply le_trans (Finset.sum_le_sum (fun v hv => ho v (mem_erase.mp (mem_sdiff.mp hv).1).1 (mem_sdiff.mp hv).2))
    simp [U]
  have allsum := Finset.sum_erase_add (univ : Finset V) (fun v => (eraseVertex F v).card) (mem_univ z)
  rw [←total F r hu, ←allsum]
  change (∑ v ∈ U, (eraseVertex F v).card) + _ ≤ _
  rw [split]
  have sz : (U \ S).card = Fintype.card V - 1 - S.card := by
    rw [card_sdiff_of_subset sub]
    simp [U]
  rw [sz] at b
  omega

theorem eight {q : ℕ} (h : q*13 ≤ 275 + 8*272 + 7*269) : q ≤ 333 := by omega
theorem nine {q : ℕ} (h : q*13 ≤ 275 + 15*269) : q ≤ 331 := by omega

theorem support {q s : ℕ} (size : s ≤ 15) (ordinary : q ≤ 335)
    (seven : 7 ≤ s → q ≤ 334) (eightCap : 8 ≤ s → q ≤ 333)
    (nineCap : 9 ≤ s → q ≤ 331) (missing : q+s.choose 2 ≤ 380) : q+s ≤ 341 := by
  by_cases h : s ≤ 10
  · omega
  · have lo : 11 ≤ s := by omega
    interval_cases s <;> norm_num [Nat.choose] at missing <;> omega

theorem singleOutsider {E q s : ℕ} (old : q+s ≤ 341) (cover : E ≤ 135+q+s) : E ≤ 476 := by omega
theorem allNeighbours {E q : ℕ} (old : q ≤ 335) (cover : E ≤ q+120+16) : E ≤ 471 := by omega

end FleetHelpers.CentreRestriction
