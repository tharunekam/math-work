import Owner36CofactorPhase
namespace Owner36Mask

def rowBits {α : Type} (fails : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => 2*rowBits fails xs + (if fails x then 1 else 0)

theorem rowBits_test {α : Type} (fails : α → Bool) (us : List α) (i : Nat) (hi : i<us.length) :
    (rowBits fails us).testBit i = fails us[i] := by
  induction us generalizing i with
  | nil => simp at hi
  | cons u rest ih =>
    cases i with
    | zero =>
      cases v : fails u <;> simp [rowBits, v, Nat.testBit_zero, Nat.add_mod]
    | succ j =>
      have hj : j<rest.length := by simpa using hi
      have half : (2*rowBits fails rest + (if fails u then 1 else 0))/2 = rowBits fails rest := by
        cases v : fails u <;> simp <;> omega
      rw [rowBits,Nat.testBit_succ,half]
      exact ih j hj

theorem stored_row_sound {α : Type} (us : List α) (fails : α → Bool) (m : Nat)
    (verified : m = rowBits fails us) (P : α → Prop)
    (sound : ∀ u ∈ us, fails u = true → P u)
    (i : Nat) (hi : i<us.length) (hit : m.testBit i=true) : P us[i] := by
  rw [verified,rowBits_test fails us i hi] at hit
  exact sound us[i] (List.getElem_mem hi) hit

theorem missing_rank_bad (rs : List Rank) (period : Nat) (h : (period,period) ∈ rs) :
    Bad rs :=
  Or.inl ⟨(period,period),h,Nat.le_refl _⟩

theorem normalized_pair_bad (rs : List Rank) (t₁ t₂ x y a b : Nat)
    (left : (t₁,(x+a)%t₁) ∈ rs) (right : (t₂,(y+b)%t₂) ∈ rs)
    (positive : 0 < t₁.gcd t₂)
    (conflict : (x+relativePhase a b (t₁.gcd t₂))%(t₁.gcd t₂) ≠ y%(t₁.gcd t₂)) :
    Bad rs := by
  refine Or.inr ⟨_,left,_,right,?_⟩
  intro agreement
  apply conflict
  exact (normalized_compatibility t₁ t₂ x y a b (t₁.gcd t₂) positive
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).mp agreement

end Owner36Mask
