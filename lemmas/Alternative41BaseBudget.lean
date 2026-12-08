import Alternative41Seeds
import Alternative41Tail

namespace Alternative41BaseBudget

open Alternative41Seeds

private theorem split_sum (xs : List Nat) (f : Nat → Nat) (t : Nat → Bool) :
    (xs.map f).sum =
      ((xs.filter t).map f).sum + ((xs.filter (fun p => !(t p))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : t x <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]

private theorem anchor_numbers : ∀ j : Fin 16,
    1000 ≤ anchorProduct j * (if j.val = 0 then 1000 else 1) := by decide +kernel

private theorem tail_price (p L : Nat) (hp : 3 ≤ p) :
    (p+1) * (coeff p * (L/(p-1))) ≤ 12 * (11*L) := by
  have hc : coeff p ≤ 64 := by unfold coeff; split <;> (first | decide | split <;> decide)
  have hfactor : p+1 ≤ 2*(p-1) := by omega
  calc
    (p+1) * (coeff p * (L/(p-1))) ≤ (2*(p-1)) * (64 * (L/(p-1))) :=
      Nat.mul_le_mul hfactor (Nat.mul_le_mul_right _ hc)
    _ = 128 * ((p-1)*(L/(p-1))) := by
      change _ = (2*64) * _
      ac_rfl
    _ ≤ 128 * L := Nat.mul_le_mul_left _ (Nat.mul_div_le L (p-1))
    _ ≤ 12*(11*L) := by omega

/-- All admissible bases, with no upper bounds on their dyadic or 41-adic
exponents. Scale is arbitrary, including scales that are not common multiples. -/
theorem budget_bound (ps : List Nat) (L : Nat) (nd : ps.Nodup)
    (rep : ∀ p ∈ ps, ∃ j b c, j < 16 ∧ 1 ≤ b ∧ p+1 = 2^b*41^c*anchorProduct j)
    (size : ∀ p ∈ ps, 18128 < p) (absent : 26407 ∉ ps ∧ 53791 ∉ ps)
    (prime : ∀ p ∈ ps, ∀ d, 1 < d → d < p → p % d ≠ 0) :
    10^12 * (ps.map (fun p => coeff p*(L/(p-1)))).sum ≤ 1753600000 * L := by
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
  have hfinite : 10^12 * (lo.map f).sum ≤ (32*54214059)*L :=
    Nat.le_trans (scaled_sum lo L (fun p hp => Nat.lt_trans (by decide) (size p (lo_eq p hp).1)))
      (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 32 hbelow))
  have hrep : ∀ p ∈ hi, ∃ j b c, j<16 ∧ 1≤b ∧ (26≤b ∨ 5≤c) ∧ p+1=2^b*41^c*anchorProduct j := by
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
      (by unfold base; omega) (size p hps) ⟨fun h => absent.1 (h ▸ hps), fun h => absent.2 (h ▸ hps)⟩ (prime p hps)
  have htail := Alternative41Tail.tail_bound hi (11*L) f anchorProduct hndh
    (fun j hj => anchor_numbers ⟨j,hj⟩) hrep
    (fun p hp => tail_price p L (by have h := size p (hi_eq p hp).1; omega))
  have hs := split_sum ps f t
  change (ps.map f).sum = (lo.map f).sum + (hi.map f).sum at hs
  change 10^12*(ps.map f).sum ≤ _
  rw [hs, Nat.mul_add]
  omega

#print axioms budget_bound

end Alternative41BaseBudget

