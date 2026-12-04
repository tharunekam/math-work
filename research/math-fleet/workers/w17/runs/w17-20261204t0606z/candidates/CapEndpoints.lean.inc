-- Research fragment: append to VegaCap.lean. NOT KERNEL CHECKED.
namespace MathFleetVegaCap

theorem adj_irrefl (j : V) : ¬ adj j j := by
  rcases j with p | p <;> fin_cases p <;> decide

set_option maxHeartbeats 800000 in
theorem weighted_pair_secant (c : V → ℝ) (S : Finset V)
    (j : V) (l r u : ℝ) :
    (u - l) * (Q (fill c S j r) +
      Q (fun z => c z - fill c S j r z)) =
    (u - r) * (Q (fill c S j l) +
      Q (fun z => c z - fill c S j l z)) +
    (r - l) * (Q (fill c S j u) +
      Q (fun z => c z - fill c S j u z)) := by
  classical
  simp only [Q, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : adj x y
  · simp only [if_pos hxy]
    by_cases hxj : x = j
    · subst x
      by_cases hyj : y = j
      · subst y
        exact (adj_irrefl j hxy).elim
      · by_cases hxS : j ∈ S <;> by_cases hyS : y ∈ S <;>
          simp [fill, hxS, hyS, hyj] <;> ring
    · by_cases hyj : y = j
      · subst y
        by_cases hxS : x ∈ S <;> by_cases hyS : j ∈ S <;>
          simp [fill, hxS, hyS, hxj] <;> ring
      · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
          simp [fill, hxS, hyS, hxj, hyj] <;> ring
  · simp [hxy]

theorem weighted_pair_le_endpoints (c : V → ℝ) (S : Finset V)
    (j : V) (l r u B : ℝ) (hlr : l ≤ r) (hru : r ≤ u)
    (hl : Q (fill c S j l) +
      Q (fun z => c z - fill c S j l z) ≤ B)
    (hu : Q (fill c S j u) +
      Q (fun z => c z - fill c S j u z) ≤ B) :
    Q (fill c S j r) +
      Q (fun z => c z - fill c S j r z) ≤ B := by
  by_cases hlu : l < u
  · have hmul : (u - l) * (Q (fill c S j r) +
        Q (fun z => c z - fill c S j r z)) ≤ (u - l) * B := by
      calc
        _ = (u - r) * (Q (fill c S j l) +
              Q (fun z => c z - fill c S j l z)) +
            (r - l) * (Q (fill c S j u) +
              Q (fun z => c z - fill c S j u z)) :=
          weighted_pair_secant c S j l r u
        _ ≤ (u - r) * B + (r - l) * B :=
          add_le_add
            (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hru))
            (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hlr))
        _ = (u - l) * B := by ring
    exact (mul_le_mul_left (sub_pos.mpr hlu)).mp hmul
  · have hur : u ≤ r := le_trans (le_of_not_gt hlu) hlr
    have hre : r = u := le_antisymm hru hur
    simpa only [hre] using hu

theorem cap_cell_pair (w c : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hcap : ∀ z, w z ≤ c z) (S : Finset V) (j : V)
    (hj : j ∉ S) (hleft : (∑ z ∈ S, c z) ≤ 1 / 2)
    (hright : (∑ z ∈ (insert j S)ᶜ, c z) ≤ 1 / 2)
    (hl : Q (fill c S j (1 / 2 - ∑ z ∈ S, c z)) +
      Q (fun z => c z - fill c S j (1 / 2 - ∑ x ∈ S, c x) z) ≤ 2 / 25)
    (hu : Q (fill c S j ((∑ z, c z) - (∑ z ∈ S, c z) - 1 / 2)) +
      Q (fun z => c z -
        fill c S j ((∑ x, c x) - (∑ x ∈ S, c x) - 1 / 2) z) ≤ 2 / 25) :
    (∑ z ∈ S, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ S, w z) ≤ w j ∧
      25 * (Q (choose w S j) +
        Q (fun z => w z - choose w S j z)) ≤ 2 := by
  classical
  have hS : (∑ z ∈ S, w z) ≤ ∑ z ∈ S, c z :=
    Finset.sum_le_sum fun z _ => hcap z
  have hrest : (∑ z ∈ (insert j S)ᶜ, w z) ≤
      ∑ z ∈ (insert j S)ᶜ, c z :=
    Finset.sum_le_sum fun z _ => hcap z
  have hwpart := Finset.sum_compl_add_sum (insert j S) w
  rw [Finset.sum_insert hj, hsum] at hwpart
  have hcpart := Finset.sum_compl_add_sum (insert j S) c
  rw [Finset.sum_insert hj] at hcpart
  have hm : (∑ z ∈ S, w z) ≤ 1 / 2 := le_trans hS hleft
  let r : ℝ := 1 / 2 - ∑ z ∈ S, w z
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hp : r ≤ w j := by dsimp [r]; linarith
  have hrl : 1 / 2 - (∑ z ∈ S, c z) ≤ r := by
    dsimp [r]
    linarith
  have hru : r ≤ (∑ z, c z) - (∑ z ∈ S, c z) - 1 / 2 := by
    dsimp [r]
    linarith [hcap j]
  have he := weighted_pair_le_endpoints c S j
    (1 / 2 - ∑ z ∈ S, c z) r
    ((∑ z, c z) - (∑ z ∈ S, c z) - 1 / 2) (2 / 25)
    hrl hru hl hu
  have hwc := pair_le_weighted_upper w c hw hcap S j r hr hp
  refine ⟨hm, hp, ?_⟩
  change 25 * (Q (fill w S j r) +
    Q (fun z => w z - fill w S j r z)) ≤ 2
  linarith

end MathFleetVegaCap
