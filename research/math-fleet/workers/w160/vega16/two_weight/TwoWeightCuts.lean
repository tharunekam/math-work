import Vega16Band

/-! Two complementary cuts for the registered 16-vertex Vega graph. Each cut has
the same three edge counts on its two sides, distinguishing core, cross and crown edges. -/
namespace W160TwoWeight

open W160VegaRounding

private def sourceIndex : V → ℕ
  | .inl p => p.val
  | .inr t => 8 + t.val

private def side (mixed : Bool) (x : V) : Bool :=
  (if mixed then 27000 else 27151 : ℕ).testBit (sourceIndex x)

/-- A decidable arithmetic description of the two fixed masks. -/
private def explicitSide (mixed : Bool) (x : V) : Bool :=
  let j := sourceIndex x
  if mixed then decide (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
    j = 8 ∨ j = 11 ∨ j = 13 ∨ j = 14)
  else decide (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
    j = 9 ∨ j = 11 ∨ j = 13 ∨ j = 14)

private theorem side_table : ∀ k x, side k x = explicitSide k x := by decide

def cap (a b : ℝ) : V → ℝ
  | .inl _ => a
  | .inr _ => b

def cost (mixed : Bool) (a b : ℝ) : ℝ :=
  if mixed then a^2 + a*b + 2*b^2 else a^2 + 4*a*b

private def part (k c : Bool) (w : V → ℝ) (x : V) : ℝ :=
  if side k x = c then w x else 0

private theorem split_mass (k : Bool) (w : V → ℝ) :
    (∑ x, part k true w x) + (∑ x, part k false w x) = ∑ x, w x := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : side k x <;> simp [part,h]

private theorem cap_mass (k c : Bool) (a b : ℝ) :
    (∑ x, part k c (cap a b) x) = 4*a + 4*b := by
  rw [sum_V]
  cases k <;> cases c <;> norm_num [part,side_table,explicitSide,sourceIndex,cap] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cap_energy (k c : Bool) (a b : ℝ) :
    energy (part k c (cap a b)) = 2 * cost k a b := by
  cases k <;> cases c <;> simp only [energy,sum_V] <;>
    norm_num [adj, part, side_table, explicitSide, sourceIndex, cap, cost, Fin.ext_iff] <;> ring

/-- The heavier side can be scaled to a feasible half even when every actual
vertex weight differs from both of the nominal capacities. -/
theorem bounded_half (k : Bool) (w : V → ℝ) (a b : ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ cap a b x) (hn : (∑ x, w x) = 1) :
    ∃ s : V → ℝ, (∀ x, 0 ≤ s x ∧ s x ≤ w x) ∧ (∑ x, s x) = 1/2 ∧
      energy s ≤ 2 * cost k a b := by
  obtain ⟨c,hc⟩ : ∃ c : Bool, (1/2 : ℝ) ≤ ∑ x, part k c w x := by
    by_cases h : (1/2 : ℝ) ≤ ∑ x, part k true w x
    · exact ⟨true,h⟩
    · refine ⟨false,?_⟩
      have htotal := (split_mass k w).trans hn
      linarith
  let M := ∑ x, part k c w x
  have hM : 0 < M := by change 0 < ∑ x, part k c w x; linarith
  let t : ℝ := (1/2)/M
  have ht0 : 0 ≤ t := div_nonneg (by norm_num) hM.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hM).mpr (by simpa [M] using hc)
  let s : V → ℝ := fun x => t * part k c w x
  have hs (x : V) : 0 ≤ s x ∧ s x ≤ w x := by
    by_cases h : side k x = c
    · simpa [s,part,h] using
        And.intro (mul_nonneg ht0 (hw x).1) (mul_le_of_le_one_left (hw x).1 ht1)
    · simp [s,part,h,(hw x).1]
  have hu (x : V) : s x ≤ part k c (cap a b) x := by
    by_cases h : side k x = c
    · simpa [part,h] using (hs x).2.trans (hw x).2
    · simp [s,part,h]
  have hm : (∑ x, s x) = 1/2 := by
    change (∑ x, t * part k c w x) = 1/2
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hM.ne'
  have he := W160RobustHalf.energy_mono adj (fun x => (hs x).1) hu
  change energy s ≤ energy (part k c (cap a b)) at he
  rw [cap_energy] at he
  exact ⟨s,hs,hm,he⟩

theorem sparse_mask_of_caps (w : V → ℝ) (a b : ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ cap a b x) (hn : (∑ x, w x) = 1)
    (h : 50 * min (a^2+4*a*b) (a^2+a*b+2*b^2) ≤ 1) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ x ∈ I, w x) ≤ 1/2 ∧
      1/2 - (∑ x ∈ I, w x) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  by_cases low : a^2+4*a*b ≤ a^2+a*b+2*b^2
  · rw [min_eq_left low] at h
    obtain ⟨s,hs,hm,he⟩ := bounded_half false w a b hw hn
    change energy s ≤ 2*(a^2+4*a*b) at he
    apply mask_of_half w s hs hm
    linarith
  · rw [min_eq_right (le_of_not_ge low)] at h
    obtain ⟨s,hs,hm,he⟩ := bounded_half true w a b hw hn
    change energy s ≤ 2*(a^2+a*b+2*b^2) at he
    apply mask_of_half w s hs hm
    linarith

/-- At the symmetric weighting both halves of the same partition attain the
stated paired energy. The lower bound for this pair is checked in envelope.py. -/
theorem exact_partition (k : Bool) (a b : ℝ) (h : a+b=1/8) :
    ∃ t : V → ℝ, (∑ x, t x) = 1/2 ∧
      energy t + energy (fun x => cap a b x - t x) = 4 * cost k a b := by
  refine ⟨part k true (cap a b), ?_, ?_⟩
  · rw [cap_mass]
    linarith
  · have eq : (fun x => cap a b x - part k true (cap a b) x) = part k false (cap a b) := by
      funext x
      cases hx : side k x <;> simp [part,hx]
    rw [eq,cap_energy,cap_energy]
    ring

/-- Both sides attain the nominal cut cost and split every coordinate without
dividing its capacity. These facts allow simultaneous transport of the halves. -/
theorem reference_split (k : Bool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a+b=1/8) :
    ∃ u v : V → ℝ, (∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ v x) ∧
      (∑ x, u x) = 1/2 ∧ (∑ x, v x) = 1/2 ∧
      (∀ x, u x = 0 ∨ v x = 0) ∧ (∀ x, u x + v x = cap a b x) ∧
      energy u + energy v = 4 * cost k a b := by
  have hc (x : V) : 0 ≤ cap a b x := by cases x <;> assumption
  have hp (c : Bool) (x : V) : 0 ≤ part k c (cap a b) x := by
    by_cases e : side k x = c <;> simp [part,e,hc x]
  have hm (c : Bool) : (∑ x, part k c (cap a b) x) = 1/2 := by rw [cap_mass]; linarith
  refine ⟨part k true (cap a b),part k false (cap a b),hp true,hp false,hm true,hm false,?_,?_,?_⟩
  · intro x
    cases e : side k x <;> simp [part,e]
  · intro x
    cases e : side k x <;> simp [part,e]
  · rw [cap_energy,cap_energy]
    ring

end W160TwoWeight
