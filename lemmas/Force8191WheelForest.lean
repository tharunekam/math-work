module
prelude
public import Force8191Wheel
public import Force8191Tail
public import Force8191ForestSupport
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.Data.AC
public section

namespace Force8191WheelBudget

open Force8191Wheel

private theorem split_sum (xs : List Nat) (f : Nat → Nat) (t : Nat → Bool) :
    (xs.map f).sum =
      ((xs.filter t).map f).sum + ((xs.filter (fun p => !(t p))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : t x <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]

private theorem anchor_numbers : ∀ j : Fin 8,
    1000 ≤ anchorProduct j * (if j.val = 0 then 1000 else 1) := by decide +kernel

private theorem tail_price (p L : Nat) (hp : 3 ≤ p) :
    (p+1) * (coeff p * (L/(p-1))) ≤ 12 * L := by
  have hc : coeff p ≤ 6 := by unfold coeff; split <;> decide
  have hfactor : p+1 ≤ 2*(p-1) := by omega
  calc
    (p+1) * (coeff p * (L/(p-1))) ≤ (2*(p-1)) * (6 * (L/(p-1))) :=
      Nat.mul_le_mul hfactor (Nat.mul_le_mul_right _ hc)
    _ = 12 * ((p-1)*(L/(p-1))) := by
      change _ = (2*6) * _
      ac_rfl
    _ ≤ 12 * L := Nat.mul_le_mul_left _ (Nat.mul_div_le L (p-1))

/-- All admissible bases, with no upper bounds on their dyadic or 41-adic
exponents. Scale is arbitrary, including scales that are not common multiples. -/
theorem budget_bound (ps : List Nat) (L : Nat) (nd : ps.Nodup)
    (rep : ∀ p ∈ ps, ∃ j b c, j < 8 ∧ 1 ≤ b ∧ p+1 = 2^b*41^c*anchorProduct j)
    (size : ∀ p ∈ ps, 5641 < p) (absent : 8191 ∉ ps)
    (prime : ∀ p ∈ ps, ∀ d, 1 < d → d < p → p % d ≠ 0) :
    10^12 * (ps.map (fun p => coeff p*(L/(p-1)))).sum ≤ 525000000 * L := by
  let t : Nat → Bool := fun p => grid.contains p
  let f : Nat → Nat := fun p => coeff p * (L/(p-1))
  let lo := ps.filter t
  let hi := ps.filter (fun p => !(t p))
  have lo_eq : ∀ p ∈ lo, p ∈ ps ∧ p ∈ grid := by
    intro p hp
    obtain ⟨hs, ht⟩ := List.mem_filter.mp hp
    exact ⟨hs, List.contains_iff_mem.mp ht⟩
  have hi_eq : ∀ p ∈ hi, p ∈ ps ∧ p ∉ grid := by
    intro p hp
    obtain ⟨hs, ht⟩ := List.mem_filter.mp hp
    refine ⟨hs, fun h => ?_⟩
    change (!(grid.contains p)) = true at ht
    simp at ht
    exact ht h
  have hndl : lo.Nodup := List.Pairwise.filter _ nd
  have hndh : hi.Nodup := List.Pairwise.filter _ nd
  have hbelow := subset_sum lo grid price hndl (fun p hp => (lo_eq p hp).2)
  rw [grid_total] at hbelow
  have hfinite : 10^12 * (lo.map f).sum ≤ (3*174823002)*L :=
    Nat.le_trans (scaled_sum lo L (fun p hp => Nat.lt_trans (by decide) (size p (lo_eq p hp).1)))
      (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 hbelow))
  have hrep : ∀ p ∈ hi, ∃ j b c, j<8 ∧ 1≤b ∧ (26≤b ∨ 5≤c) ∧ p+1=2^b*41^c*anchorProduct j := by
    intro p hp
    obtain ⟨hps, hng⟩ := hi_eq p hp
    obtain ⟨j,b,c,hj,hb,he⟩ := rep p hps
    refine ⟨j,b,c,hj,hb, ?_,he⟩
    by_cases hb' : 25 < b
    · exact Or.inl hb'
    by_cases hc : 5 ≤ c
    · exact Or.inr hc
    apply False.elim
    apply hng
    exact base_mem_grid (j := j) (b := b) (c := c) (p := p) hj hb (by omega) (by omega)
      (by unfold base; omega) (size p hps) (fun h => absent (h ▸ hps)) (prime p hps)
  have htail := Force8191Tail.tail_bound hi L f anchorProduct hndh
    (fun j hj => anchor_numbers ⟨j,hj⟩) hrep
    (fun p hp => tail_price p L (by have h := size p (hi_eq p hp).1; omega))
  have hs := split_sum ps f t
  change (ps.map f).sum = (lo.map f).sum + (hi.map f).sum at hs
  change 10^12*(ps.map f).sum ≤ _
  rw [hs, Nat.mul_add]
  omega

#print axioms budget_bound

end Force8191WheelBudget


namespace Force8191WheelForest

open Force8191ForestSupport

def caps : List Nat :=
  [1,1303,3301,3361,1303*3301,1303*3361,3301*3361,1303*3301*3361]

private theorem anchor_index {C : Nat} (hc : C ∈ caps) :
    ∃ j : Fin 8, C = Force8191Wheel.anchorProduct j := by
  have cert : caps.all (fun t => decide (∃ j : Fin 8, t = Force8191Wheel.anchorProduct j)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp cert C hc)

/-- The unrestricted finite residual support has total reciprocal weight at
most 175 parts per million. The hypotheses are precisely the simple-prime
and unique-supply data available for points outside the nine-prime core. -/
theorem mass_bound (V : List Nat) (nd : V.Nodup) (large : ∀ p ∈ V, 5641<p)
    (absent : 8191 ∉ V) (prime : ∀ p ∈ V, ∀ a, 1<a → a<p → p%a≠0)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (edge : ∀ p ∈ V, ∀ q ∈ V, q ∣ p+1 → 2*q ≤ p+1)
    (represent : ∀ p ∈ V, (∀ q ∈ V, ¬q ∣ p+1) →
      ∃ b c C : Nat, 1≤b ∧ C ∈ caps ∧ p+1 = 2^b*41^c*C) :
    1000000*(V.map (fun p => denominator V/(p-1))).sum ≤ 175*denominator V := by
  have tree := support_bound V nd (fun p hp => by have := large p hp; omega) unique
    (fun p hp q hq hd => by have := edge p hp q hq hd; omega)
    (fun p hp q _ hd hh => strong_edge (by have := large p hp; omega) (prime p hp) hd hh)
  have base := Force8191WheelBudget.budget_bound (leaves V) (denominator V) (leaves_nodup nd)
    (by
      intro p hp
      obtain ⟨hV,leaf⟩ := mem_leaves.mp hp
      obtain ⟨b,c,C,hb,hC,he⟩ := represent p hV leaf
      obtain ⟨j, hj⟩ := anchor_index hC
      exact ⟨j,b,c,j.isLt,hb,hj ▸ he⟩)
    (fun p hp => large p (mem_leaves.mp hp).1)
    (fun hp => absent (mem_leaves.mp hp).1)
    (fun p hp => prime p (mem_leaves.mp hp).1)
  change 1000000000000*((leaves V).map
    (fun p => coefficient p*(denominator V/(p-1)))).sum ≤ 525000000*denominator V at base
  omega

end Force8191WheelForest
