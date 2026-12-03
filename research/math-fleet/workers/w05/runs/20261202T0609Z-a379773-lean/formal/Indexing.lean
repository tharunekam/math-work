import SourceBridge

/-! The source indexes its strict records by `Nat.nth`. The score is unbounded,
so every index selects an actual record. -/
namespace A379773
open OMA.S_oeis_a379773

theorem exists_record_score_gt (t : ℕ) : ∃ k, IsRecord k ∧ t < count k := by
  classical
  let E : List ℕ := [2*(t+3), 1]
  have had : Admissible E := by
    refine ⟨by simp [E], ?_, 2*(t+3), by simp [E], by omega⟩
    intro e he
    simp [E] at he
    rcases he with rfl|rfl <;> omega
  have he : t < score E := by simp [E,score]; omega
  obtain ⟨ha,hc⟩ := value_admissible had
  have hex : ∃ k, InA378767 k ∧ t < count k := ⟨value E, ha, hc ▸ he⟩
  obtain ⟨hx,hgt⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨hx, ?_⟩, hgt⟩
  intro j hj hA
  have hnot := Nat.find_min hex hj
  exact (le_of_not_gt (fun h => hnot ⟨hA,h⟩)).trans_lt hgt

theorem infinite_records : (Set.ofPred IsRecord).Infinite := by
  have hs : (count '' (Set.ofPred IsRecord)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro t
    obtain ⟨k,hk,hgt⟩ := exists_record_score_gt t
    exact ⟨count k, ⟨k,hk,rfl⟩, hgt⟩
  exact fun hf => hs (hf.image count)

theorem indexed_tail_of_threshold (h0 : a 69 = 293388480000)
    (h : ∀ k, 293388480000 < k → IsRecord k → InA286708 k) :
    ∀ n, 70 ≤ n → InA286708 (a n) := by
  intro n hn
  have hlt : a 69 < a n := by
    apply Nat.nth_strictMono infinite_records
    omega
  rw [h0] at hlt
  exact h _ hlt (Nat.nth_mem_of_infinite infinite_records _)

end A379773
