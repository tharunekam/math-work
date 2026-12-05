import Mathlib

/-! A proof-producing pruning rule for the bounded transversal search
used by W67's five-clique covering calculations. A budget of b selected
points cannot meet more than b times the maximum number of rows met
by one point. This lemma is independent of any particular finite census. -/
namespace FleetHelpers.FiveCoverSearchPrune

def uncovered (x : Nat) (rs : List (List Nat)) : List (List Nat) :=
  rs.filter fun r => !r.contains x

def hits (x : Nat) (rs : List (List Nat)) : Nat :=
  (rs.filter fun r => r.contains x).length

theorem split (x : Nat) (rs : List (List Nat)) :
    (uncovered x rs).length + hits x rs = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.contains x <;>
      simp [uncovered, hits, h] at ih ⊢ <;> omega

theorem hits_uncovered_le (x y : Nat) (rs : List (List Nat)) :
    hits y (uncovered x rs) ≤ hits y rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases hx : r.contains x <;> cases hy : r.contains y <;>
      simp [uncovered, hits, hx, hy] at ih ⊢ <;> omega

theorem hits_zero (x : Nat) (rs : List (List Nat))
    (h : x ∉ rs.flatten) : hits x rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr : x ∉ r := by
      intro hm
      exact h (by simp [hm])
    have ht : x ∉ rs.flatten := by
      intro hm
      exact h (by simp [hm])
    have htail := ih ht
    simp [hits] at htail
    simpa [hits, hr] using htail

def cap (rs : List (List Nat)) : Nat :=
  rs.flatten.toFinset.sup fun x => hits x rs

theorem hits_le_cap (x : Nat) (rs : List (List Nat)) :
    hits x rs ≤ cap rs := by
  by_cases h : x ∈ rs.flatten
  · unfold cap
    exact Finset.le_sup (f := fun v => hits v rs) (by simpa using h)
  · rw [hits_zero x rs h]
    exact Nat.zero_le _

/-- The counting inequality allows repeated rows; it does not require
a simple incidence matrix or any bound on the sizes of the rows. -/
theorem cover_count (b c : Nat) (rs : List (List Nat)) (S : Finset Nat)
    (hc : S.card ≤ b)
    (hh : ∀ r ∈ rs, ∃ x ∈ S, x ∈ r)
    (hm : ∀ x ∈ S, hits x rs ≤ c) : rs.length ≤ b * c := by
  induction b generalizing rs S with
  | zero =>
    cases rs with
    | nil => simp
    | cons r rs =>
      obtain ⟨x,hx,_⟩ := hh r (by simp)
      have hp : 0 < S.card := Finset.card_pos.mpr ⟨x,hx⟩
      omega
  | succ b ih =>
    cases rs with
    | nil => simp
    | cons r rs =>
      obtain ⟨x,hx,_⟩ := hh r (by simp)
      let rem := uncovered x (r :: rs)
      have hc' : (S.erase x).card ≤ b := by
        rw [Finset.card_erase_of_mem hx]
        omega
      have hh' : ∀ q ∈ rem, ∃ y ∈ S.erase x, y ∈ q := by
        intro q hq
        change q ∈ (r :: rs).filter (fun q => !q.contains x) at hq
        obtain ⟨hqr,hn⟩ := List.mem_filter.mp hq
        obtain ⟨y,hy,hyq⟩ := hh q hqr
        have hne : y ≠ x := by
          intro h
          subst y
          simp [hyq] at hn
        exact ⟨y,Finset.mem_erase.mpr ⟨hne,hy⟩,hyq⟩
      have hm' : ∀ y ∈ S.erase x, hits y rem ≤ c := by
        intro y hy
        exact (hits_uncovered_le x y (r :: rs)).trans
          (hm y (Finset.mem_erase.mp hy).2)
      have hi := ih rem (S.erase x) hc' hh' hm'
      have hs := split x (r :: rs)
      change rem.length + hits x (r :: rs) = (r :: rs).length at hs
      have hx' := hm x hx
      rw [Nat.succ_mul]
      omega

def search : Nat → List (List Nat) → Bool
  | 0, rs => rs.isEmpty
  | _+1, [] => true
  | b+1, r::rs =>
      if (b+1) * cap (r::rs) < (r::rs).length then false
      else r.any fun x => search b (uncovered x rs)

theorem search_complete (b : Nat) (rs : List (List Nat)) (S : Finset Nat)
    (hc : S.card ≤ b)
    (hh : ∀ r ∈ rs, ∃ x ∈ S, x ∈ r) :
    search b rs = true := by
  induction b generalizing rs S with
  | zero =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      obtain ⟨x,hx,_⟩ := hh r (by simp)
      have hp : 0 < S.card := Finset.card_pos.mpr ⟨x,hx⟩
      omega
  | succ b ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have hb := cover_count (b+1) (cap (r::rs)) (r::rs) S hc hh
        (fun x _ => hits_le_cap x _)
      change (if (b+1) * cap (r::rs) < (r::rs).length then false
        else r.any fun x => search b (uncovered x rs)) = true
      rw [if_neg (not_lt_of_ge hb)]
      obtain ⟨x,hx,hxr⟩ := hh r (by simp)
      have hc' : (S.erase x).card ≤ b := by
        rw [Finset.card_erase_of_mem hx]
        omega
      apply List.any_eq_true.mpr
      refine ⟨x,hxr,ih _ _ hc' ?_⟩
      intro q hq
      change q ∈ rs.filter (fun q => !q.contains x) at hq
      obtain ⟨hqr,hn⟩ := List.mem_filter.mp hq
      obtain ⟨y,hy,hyq⟩ := hh q (by simp [hqr])
      have hne : y ≠ x := by
        intro h
        subst y
        simp [hyq] at hn
      exact ⟨y,Finset.mem_erase.mpr ⟨hne,hy⟩,hyq⟩

end FleetHelpers.FiveCoverSearchPrune
