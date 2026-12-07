import W9061584.Evaluator

namespace W9061584.Search

/-- Explicit proper-divisor sets used by the small arithmetic filter. -/
def witnessRows : ℕ → List (ℕ × Finset ℕ)
  | 14 => [(11, {3, 11}), (13, {1, 13})]
  | 18 => [(17, {1, 17})]
  | 22 => [(7, {1, 21}), (13, {9, 13}), (19, {3, 19})]
  | 26 => [(13, {1, 3, 9, 13}), (17, {9, 17}), (23, {3, 23})]
  | 34 => [(7, {1, 3, 9, 21}), (11, {1, 33}), (31, {3, 31})]
  | 38 => [(7, {1, 7, 9, 21}), (11, {11, 27}), (29, {9, 29}), (37, {1, 37})]
  | 42 => [(11, {9, 33}), (13, {3, 39}), (29, {1, 3, 9, 29}), (41, {1, 41})]
  | 46 => [(7, {3, 7, 9, 27}), (11, {1, 3, 9, 33}), (19, {19, 27}), (37, {9, 37}), (43, {3, 43})]
  | 54 => [(11, {1, 9, 11, 33}), (17, {3, 51}), (23, {1, 3, 23, 27}), (41, {1, 3, 9, 41}), (53, {1, 53})]
  | 58 => [(7, {1, 9, 21, 27}), (19, {1, 57}), (31, {27, 31})]
  | 62 => [(13, {1, 9, 13, 39}), (23, {3, 9, 23, 27}), (31, {1, 3, 27, 31}), (49, {1, 3, 9, 49}), (53, {9, 53}), (59, {3, 59}), (61, {1, 61})]
  | _ => []

def rowOK (δ : ℕ) (r : ℕ × Finset ℕ) : Bool :=
  decide ((∑ d ∈ r.2, d) = δ ∧ ∀ d ∈ r.2, d ∣ Nat.lcm 27 r.1 ∧ d ≤ 62)

theorem cores_from_rows {δ : ℕ} (hδ : δ ∈ goals) :
    cores δ = (witnessRows δ).map Prod.fst := by
  simp only [goals, List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem witness_rows_valid {δ : ℕ} (hδ : δ ∈ goals) :
    (witnessRows δ).all (rowOK δ) = true := by
  simp only [goals, List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem covered_subset {n A δ : ℕ} (hδ : δ ∈ goals) (hn : 62 < n) (h27 : 27 ∣ n)
    (hA : A ∣ n) (h : covered A δ = true) :
    ∃ D ⊆ n.properDivisors, (∑ d ∈ D, d) = δ := by
  unfold covered at h
  obtain ⟨k,hk,hm⟩ := List.any_eq_true.mp h
  have hkn : k ∣ n := (Nat.dvd_of_mod_eq_zero (eq_of_beq hm)).trans hA
  rw [cores_from_rows hδ] at hk
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hk
  have hdiv : Nat.lcm 27 r.1 ∣ n := Nat.lcm_dvd h27 (by simpa only [he] using hkn)
  have hv := List.all_eq_true.mp (witness_rows_valid hδ) r hr
  change decide ((∑ d ∈ r.2, d) = δ ∧ ∀ d ∈ r.2, d ∣ Nat.lcm 27 r.1 ∧ d ≤ 62) = true at hv
  obtain ⟨hs,hd⟩ := of_decide_eq_true hv
  refine ⟨r.2, ?_, hs⟩
  intro d h
  obtain ⟨h₁,h₂⟩ := hd d h
  exact Nat.mem_properDivisors.mpr ⟨h₁.trans hdiv, h₂.trans_lt hn⟩

end W9061584.Search
