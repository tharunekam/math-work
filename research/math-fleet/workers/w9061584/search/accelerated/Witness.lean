import W9061584.Evaluator

namespace W9061584.Search

/-- Explicit proper-divisor sets used by the small arithmetic filter. -/
def witnessRows : ℕ → List (ℕ × Finset ℕ)
  | 14 => [(11, {3, 11}), (13, {1, 13})]
  | 18 => [(17, {1, 17}), (77, {7, 11})]
  | 22 => [(7, {1, 21}), (13, {9, 13}), (19, {3, 19})]
  | 26 => [(13, {1, 3, 9, 13}), (17, {9, 17}), (23, {3, 23}), (133, {7, 19})]
  | 34 => [(7, {7, 27}), (11, {1, 33}), (31, {3, 31}), (221, {1, 3, 13, 17})]
  | 38 => [(7, {1, 3, 7, 27}), (11, {11, 27}), (29, {9, 29}), (37, {1, 37})]
  | 42 => [(11, {9, 33}), (13, {3, 39}), (29, {1, 3, 9, 29}), (41, {1, 41}), (119, {1, 3, 17, 21}), (161, {3, 7, 9, 23}), (217, {1, 3, 7, 31}), (437, {19, 23})]
  | 46 => [(7, {3, 7, 9, 27}), (11, {1, 3, 9, 33}), (19, {19, 27}), (37, {9, 37}), (43, {3, 43}), (299, {1, 9, 13, 23}), (377, {1, 3, 13, 29}), (493, {17, 29})]
  | 54 => [(11, {1, 9, 11, 33}), (17, {3, 51}), (23, {1, 3, 23, 27}), (41, {1, 3, 9, 41}), (53, {1, 53}), (91, {1, 3, 7, 9, 13, 21}), (133, {1, 7, 19, 27}), (203, {1, 3, 21, 29}), (259, {1, 7, 9, 37}), (301, {1, 3, 7, 43}), (329, {7, 47}), (377, {3, 9, 13, 29}), (403, {1, 9, 13, 31}), (481, {1, 3, 13, 37}), (589, {1, 3, 19, 31})]
  | 58 => [(7, {1, 9, 21, 27}), (19, {1, 57}), (31, {27, 31}), (143, {1, 11, 13, 33}), (187, {3, 11, 17, 27}), (221, {1, 13, 17, 27}), (407, {1, 9, 11, 37}), (473, {1, 3, 11, 43}), (493, {3, 9, 17, 29}), (517, {11, 47}), (533, {1, 3, 13, 41}), (629, {1, 3, 17, 37}), (697, {17, 41})]
  | 62 => [(13, {1, 9, 13, 39}), (23, {3, 9, 23, 27}), (31, {1, 3, 27, 31}), (49, {1, 3, 9, 49}), (53, {9, 53}), (59, {3, 59}), (61, {1, 61}), (77, {1, 7, 21, 33}), (119, {1, 3, 7, 51}), (133, {7, 9, 19, 27}), (187, {11, 51}), (203, {3, 9, 21, 29}), (209, {1, 9, 19, 33}), (259, {1, 3, 21, 37}), (287, {21, 41}), (301, {3, 7, 9, 43}), (319, {29, 33}), (451, {1, 9, 11, 41}), (517, {1, 3, 11, 47}), (697, {1, 3, 17, 41}), (817, {19, 43})]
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
