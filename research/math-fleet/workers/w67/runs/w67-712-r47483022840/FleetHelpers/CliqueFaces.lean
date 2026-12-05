import FleetHelpers.CliqueDegrees

/-! Double count a weighted full face by its distinguished removed or inserted vertex. -/

namespace FleetHelpers.CliqueFaces

open Finset FleetHelpers.CliqueSwaps FleetHelpers.CliqueDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem fiber_sum (H : Finset (Finset V)) (r t : ℕ) (y : V) (w : Finset V → ℕ) :
    ∑ S ∈ (cliques H r (t+1)).filter (fun S => y ∈ S), w (S.erase y) =
      ∑ T ∈ (cliques H r t).filter (fun T => y ∈ yes H r T), w T := by
  apply sum_bij (fun S _ => S.erase y)
  · intro S hs
    obtain ⟨cl,mem⟩ := mem_filter.mp hs
    obtain ⟨sz,full⟩ := mem_cliques.mp cl
    refine mem_filter.mpr ⟨mem_cliques.mpr ⟨?_,full_mono (erase_subset _ _) full⟩,?_⟩
    · rw [card_erase_of_mem mem,sz]; omega
    · exact mem_filter.mpr ⟨mem_compl.mpr (notMem_erase y S),by rwa [insert_erase mem]⟩
  · intro S hs T ht eq
    have a := (mem_filter.mp hs).2
    have b := (mem_filter.mp ht).2
    simpa only [insert_erase a,insert_erase b] using congrArg (insert y) eq
  · intro T ht
    obtain ⟨cl,ext⟩ := mem_filter.mp ht
    obtain ⟨sz,_⟩ := mem_cliques.mp cl
    obtain ⟨away,full⟩ := mem_filter.mp ext
    have absent := mem_compl.mp away
    exact ⟨insert y T,mem_filter.mpr ⟨mem_cliques.mpr ⟨by rw [card_insert_of_notMem absent,sz],full⟩,
      mem_insert_self _ _⟩,erase_insert absent⟩
  · intro S hs
    rfl

theorem weighted_faces (H : Finset (Finset V)) (r t : ℕ) (w : Finset V → ℕ) :
    ∑ S ∈ cliques H r (t+1), ∑ y ∈ S, w (S.erase y) =
      ∑ T ∈ cliques H r t, (yes H r T).card * w T := by
  calc
    _ = ∑ S ∈ cliques H r (t+1), ∑ y : V, if y ∈ S then w (S.erase y) else 0 := by
      apply sum_congr rfl
      intro S _
      rw [← sum_filter]
      simp
    _ = ∑ y : V, ∑ S ∈ cliques H r (t+1), if y ∈ S then w (S.erase y) else 0 := sum_comm
    _ = ∑ y : V, ∑ T ∈ cliques H r t, if y ∈ yes H r T then w T else 0 := by
      refine sum_congr rfl (fun y _ => ?_)
      rw [← sum_filter,← sum_filter]
      exact fiber_sum H r t y w
    _ = ∑ T ∈ cliques H r t, ∑ y : V, if y ∈ yes H r T then w T else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro T _
      rw [← sum_filter]
      simp

theorem count_extensions (H : Finset (Finset V)) (r t : ℕ) :
    ∑ T ∈ cliques H r t, (yes H r T).card = (t+1)*(cliques H r (t+1)).card := by
  have f := weighted_faces H r t (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at f
  rw [← f]
  calc
    _ = ∑ _S ∈ cliques H r (t+1), (t+1) :=
      sum_congr rfl (fun S hs => (mem_cliques.mp hs).1)
    _ = _ := by simp [Nat.mul_comm]

/-- Each missing extension of a (t+1)-clique is witnessed on at least t+2−r faces. -/
theorem weighted_failure (H : Finset (Finset V)) (r t : ℕ) :
    (t+2-r) * (∑ S ∈ cliques H r (t+1), (no H r S).card) ≤
      ∑ T ∈ cliques H r t, (yes H r T).card*(no H r T).card := by
  rw [mul_sum,← weighted_faces H r t (fun T => (no H r T).card)]
  apply sum_le_sum
  intro S hs
  obtain ⟨sz,full⟩ := mem_cliques.mp hs
  simpa only [sz] using failed_extension_sum H r S full

end FleetHelpers.CliqueFaces
