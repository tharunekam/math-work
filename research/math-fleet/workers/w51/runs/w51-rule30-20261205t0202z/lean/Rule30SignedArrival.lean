import Rule30WesternSeparation
import Rule30EasternFirstArrival
import Rule30ArrivalSign

/-!
# Singleton columns retain their coordinates after first-arrival alignment

The eastern pair bound and the seven-reading test for opposite signs combine
with the uniform western pair bound. The time origin of each observation is
the first occupied time of its own column, so the initial white waiting time
does not enter the identification.
-/

namespace W51.SignedArrival

/-- The first-arrival record of the site at an arbitrary signed coordinate. -/
def record (z : ℤ) (r : ℕ) : Bool := Rule30.state (z.natAbs+r) z

private theorem nat_injective (f : ℕ → ℕ → Bool)
    (separates : ∀ d p : ℕ, 0 < p → ∃ r, f d r ≠ f (d+p) r) :
    Function.Injective f := by
  have distinguish (d e : ℕ) (less : d<e) : f d ≠ f e := by
    intro same
    obtain ⟨r,bad⟩ := separates d (e-d) (by omega)
    exact bad (by simpa only [show d+(e-d)=e by omega] using congrFun same r)
  intro d e eq
  rcases lt_trichotomy d e with h | h | h
  · exact False.elim (distinguish d e h eq)
  · exact h
  · exact False.elim (distinguish e d h eq.symm)

private theorem west_injective : Function.Injective WesternSeparation.trace := by
  apply nat_injective
  intro d p hp
  obtain ⟨r,_,bad⟩ := WesternSeparation.different d p hp
  exact ⟨r,bad⟩

private theorem east_injective : Function.Injective EasternFirstArrival.trace := by
  apply nat_injective
  intro d p hp
  obtain ⟨r,_,bad⟩ := EasternFirstArrival.distinct_sites d p hp
  exact ⟨r,bad⟩

/-- Among all integer sites, an age-aligned bit sequence identifies its site. -/
theorem injective : Function.Injective record := by
  intro z v h
  have signs : decide (z<0) = decide (v<0) :=
    (ArrivalSign.sign z).symm.trans ((congrArg ArrivalSign.readsWest h).trans (ArrivalSign.sign v))
  cases z with
  | ofNat d =>
    cases v with
    | ofNat e =>
      apply congrArg Int.ofNat
      apply east_injective
      exact h
    | negSucc e =>
      simp at signs
      exact False.elim ((not_lt_of_ge (show (0 : ℤ)≤(d : ℤ) by positivity)) signs)
  | negSucc d =>
    cases v with
    | ofNat e =>
      simp at signs
      exact False.elim ((not_lt_of_ge (show (0 : ℤ)≤(e : ℤ) by positivity)) signs)
    | negSucc e =>
      have eq : WesternSeparation.trace (d+1) = WesternSeparation.trace (e+1) := by
        funext r
        change Rule30.state (d+1+r) (Int.negSucc d)=Rule30.state (e+1+r) (Int.negSucc e)
        exact congrFun h r
      have nums := west_injective eq
      exact congrArg Int.negSucc (by omega)

end W51.SignedArrival
