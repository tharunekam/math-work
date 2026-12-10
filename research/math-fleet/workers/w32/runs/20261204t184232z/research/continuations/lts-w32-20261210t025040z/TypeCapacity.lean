import Mathlib.Tactic

namespace Fleet661

/-- Ordered index pairs containing a specified index, without double counting its loop. -/
def omissionSlotPairs {α : Type*} [DecidableEq α] (s : Finset α) (r : α) :
    Finset (α × α) :=
  (({r} : Finset α) ×ˢ s) ∪ ((s.erase r) ×ˢ ({r} : Finset α))

theorem omissionSlotPairs_card {α : Type*} [DecidableEq α]
    (s : Finset α) (r : α) (hr : r ∈ s) :
    (omissionSlotPairs s r).card = 2*s.card-1 := by
  have hd : Disjoint (({r} : Finset α) ×ˢ s)
      ((s.erase r) ×ˢ ({r} : Finset α)) := by
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    have hfirst : z.1 = r := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
    exact (Finset.mem_erase.mp (Finset.mem_product.mp h2).1).1 hfirst
  rw [omissionSlotPairs, Finset.card_union_of_disjoint hd]
  simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one,
    Finset.card_erase_of_mem hr]
  have hpos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨r, hr⟩
  omega

/-- Distinct prescribed indices can be allocated to the two endpoints in only two ways. -/
theorem omissionTwoSlots_card {α : Type*} [DecidableEq α]
    (r s : α) (h : r ≠ s) :
    ({(r,s),(s,r)} : Finset (α × α)).card = 2 := by
  have hn : (r,s) ≠ (s,r) := fun he => h (congrArg Prod.fst he)
  simp [hn]

/-- An attained label fiber lies in a product of two bounded index-pair sets. -/
theorem omissionTypePalette_bound {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset ((α × α) × (β × β))) (f : ((α × α) × (β × β)) → γ)
    (k : ℕ)
    (hcover : ∀ l ∈ E.image f, ∃ (R : Finset (α × α)) (C : Finset (β × β)),
      E.filter (fun e => f e = l) ⊆ R ×ˢ C ∧
        ((R.card ≤ 2 ∧ C.card ≤ k*k) ∨
         (R.card ≤ k*k ∧ C.card ≤ 2) ∨
         (R.card ≤ 2*k ∧ C.card ≤ 2*k))) :
    E.card ≤ (4*k*k)*(E.image f).card := by
  refine Finset.card_le_mul_card_image E (4*k*k) ?_
  intro l hl
  obtain ⟨R,C,hsub,hcap⟩ := hcover l hl
  have hb := Finset.card_le_card hsub
  rw [Finset.card_product] at hb
  apply hb.trans
  rcases hcap with h | h | h
  · calc
      R.card*C.card ≤ 2*(k*k) := Nat.mul_le_mul h.1 h.2
      _ ≤ 4*(k*k) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
      _ = 4*k*k := by ring
  · calc
      R.card*C.card ≤ (k*k)*2 := Nat.mul_le_mul h.1 h.2
      _ = 2*(k*k) := by ring
      _ ≤ 4*(k*k) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
      _ = 4*k*k := by ring
  · calc
      R.card*C.card ≤ (2*k)*(2*k) := Nat.mul_le_mul h.1 h.2
      _ = 4*k*k := by ring

/-- A small radius excludes a label covered by all but at most one prime. -/
theorem omissionRadius_single_slot_impossible (q p X L : ℕ)
    (hp : 0 < p) (hL : 0 < L) (hcap : L ≤ 4*X)
    (hdiv : q ∣ p*L) (hsmall : 4*X*p < q) : False := by
  have hq : q ≤ p*L := Nat.le_of_dvd (Nat.mul_pos hp hL) hdiv
  have hle : p*L ≤ p*(4*X) := Nat.mul_le_mul_left p hcap
  have he : p*(4*X) = 4*X*p := by ring
  omega

/-- At an exclusive singleton omitted slot, the opposite transport multiplier vanishes. -/
theorem genericCollision_exclusive_slot {K : Type*} [Field K]
    (s t e f : K) (hs : s ≠ 0) (ht : t = 0) (h : f*s = e*t) : f = 0 := by
  have hf : f*s = 0 := by simpa [ht] using h
  exact (mul_eq_zero.mp hf).resolve_right hs

/-- A mismatch of exact omission types forces a nonzero transported side. -/
theorem genericCollision_mismatch {K : Type*} [Field K]
    (a c e f : K) (ha : a ≠ 0) (hc : c = 0) (hf : f ≠ 0) :
    f*a-e*c ≠ 0 := by
  simpa [hc] using mul_ne_zero hf ha

end Fleet661
