import DirectCheck

/-! Compose kernel-checked direct traversals at named frontier states. The
conclusion removes exactly the discharged holes. Its depth increases by the
maximum fuel supplied for the child certificates. -/
set_option autoImplicit false
namespace SevenHigh.AutomaticCutoff.Direct

theorem more_fuel {w : Nat} {sel : Selector w} {holes : List (List Nat × Nat)}
    {X : List Nat} {N fuel : Nat} (extra : Nat)
    (h : check sel holes fuel X N = true) : check sel holes (fuel + extra) X N = true := by
  induction fuel generalizing X N with
  | zero => simp [check] at h
  | succ f ih =>
    rw [Nat.succ_add]
    by_cases hh : isHole holes X N = true
    · simp [check, hh]
    · cases hs : sel X N with
      | none => simp [check, hh, hs] at h
      | some u =>
        simp only [check, hh, Bool.false_eq_true, ↓reduceIte, hs, Bool.or_eq_true] at h ⊢
        rcases h with hn | hall
        · exact Or.inl hn
        · exact Or.inr (List.all_eq_true.mpr (fun p hp => ih (List.all_eq_true.mp hall p hp)))

theorem graft {w : Nat} {sel : Selector w} {inner outer : List (List Nat × Nat)}
    {X : List Nat} {N fuel extra : Nat}
    (children : ∀ h ∈ inner, check sel outer extra h.1 h.2 = true)
    (h : check sel inner fuel X N = true) : check sel outer (fuel + extra) X N = true := by
  induction fuel generalizing X N with
  | zero => simp [check] at h
  | succ f ih =>
    by_cases hi : isHole inner X N = true
    · have hm : (X,N) ∈ inner := by simpa [isHole] using hi
      exact (Nat.add_comm extra (f+1)) ▸ more_fuel (f+1) (children _ hm)
    · rw [Nat.succ_add]
      by_cases ho : isHole outer X N = true
      · simp [check, ho]
      · cases hs : sel X N with
        | none => simp [check, hi, hs] at h
        | some u =>
          simp only [check, hi, Bool.false_eq_true, ↓reduceIte, hs, Bool.or_eq_true] at h
          simp only [check, ho, Bool.false_eq_true, ↓reduceIte, hs, Bool.or_eq_true]
          rcases h with hn | hall
          · exact Or.inl hn
          · exact Or.inr (List.all_eq_true.mpr (fun p hp => ih (List.all_eq_true.mp hall p hp)))

end SevenHigh.AutomaticCutoff.Direct
#print axioms SevenHigh.AutomaticCutoff.Direct.more_fuel
#print axioms SevenHigh.AutomaticCutoff.Direct.graft
