import Alternative41Seeds
import Alternative41RefinedTail
import Alternative41RefinedSeeds

namespace Alternative41RefinedBudget

open Alternative41Seeds Alternative41RefinedSeeds

private theorem split_sum (xs : List Nat) (f : Nat → Nat) (t : Nat → Bool) :
    (xs.map f).sum =
      ((xs.filter t).map f).sum + ((xs.filter (fun p => !(t p))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : t x <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]

private theorem anchor_numbers : ∀ j : Fin 16,
    1000 ≤ anchor j * (if j.val = 0 then 1000 else 1) := by decide +kernel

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


/-- The residual leaf support with 26407 fixed and 131071 absent. Every
nonempty anchor group occurs at most once. All exponents are unbounded. -/
theorem budget_bound (ps : List Nat) (group : Nat → Nat) (L : Nat) (nd : ps.Nodup)
    (rep : ∀ p ∈ ps, group p < 16 ∧ ∃ b c : Nat, 1≤b ∧ p+1=2^b*41^c*anchor (group p))
    (unique : ∀ p ∈ ps, ∀ q ∈ ps, group p≠0 → group p=group q → p=q)
    (size : ∀ p ∈ ps, 18128 < p) (available : ∀ p ∈ ps, p∉banned)
    (prime : ∀ p ∈ ps, ∀ d, 1<d → d<p → p%d≠0) :
    10^12 * (ps.map (fun p => coeff p*(L/(p-1)))).sum ≤ 552589772 * L := by
  let t := fun p => (sector (group p)).contains p
  let f := fun p => coeff p*(L/(p-1))
  let lo := ps.filter t
  let hi := ps.filter (fun p => !(t p))
  have lo_eq {p : Nat} (hp : p ∈ lo) : p ∈ ps ∧ p ∈ sector (group p) := by
    obtain ⟨hs,ht⟩ := List.mem_filter.mp hp
    exact ⟨hs, List.contains_iff_mem.mp ht⟩
  have hi_eq {p : Nat} (hp : p ∈ hi) : p ∈ ps ∧ p ∉ sector (group p) := by
    obtain ⟨hs,ht⟩ := List.mem_filter.mp hp
    refine ⟨hs,fun hm => ?_⟩
    change (!(sector (group p)).contains p)=true at ht
    simp at ht
    exact ht hm
  have hfinite := finite_charge lo group (List.Pairwise.filter _ nd)
    (fun p hp => (rep p (lo_eq hp).1).1) (fun _ hp => (lo_eq hp).2)
    (fun p hp q hq => unique p (lo_eq hp).1 q (lo_eq hq).1)
  have lo_bound := Nat.le_trans
    (scaled_sum lo L (fun p hp => Nat.lt_trans (by decide) (size p (lo_eq hp).1)))
    (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 32 hfinite))
  have htail := Alternative41RefinedTail.tail_bound hi (11*L) f anchor (List.Pairwise.filter _ nd)
    (fun j hj => anchor_numbers ⟨j,hj⟩) (by
      intro p hp
      obtain ⟨hps,hn⟩ := hi_eq hp
      obtain ⟨hj,b,c,hb,he⟩ := rep p hps
      refine ⟨group p,b,c,hj,hb,?_,he⟩
      by_cases hb' : 32 < b
      · exact Or.inl hb'
      by_cases hc : 6 ≤ c
      · exact Or.inr hc
      exact False.elim (hn (mem_of_finite hb (by omega) (by omega) he (size p hps) (available p hps) (prime p hps))))
    (fun p hp => tail_price p L (by have h := size p (hi_eq hp).1; omega))
  have hs := split_sum ps f t
  change (ps.map f).sum=(lo.map f).sum+(hi.map f).sum at hs
  change 10^12*(ps.map f).sum ≤ _
  change 10^12*(lo.map f).sum ≤ (32*17266526)*L at lo_bound
  rw [hs,Nat.mul_add]
  omega

end Alternative41RefinedBudget
