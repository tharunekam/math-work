import FormalConjectures.Other.Rule30
import WhiteGap

/-! White-run duration bounds for the registered single-black-cell Rule 30 orbit. -/

namespace Rule30WhiteGap

/-- Condrey's support-radius upper bound, specialized to the genuine lone seed. -/
theorem registered_condrey (a n : ℕ) (white : ∀ k<n, Rule30.centerColumn (a+k)=false) :
    n ≤ 2*((a+1)/2)+1 :=
  condrey_bound Rule30.state (fun _ _ => rfl) (fun _ => rfl) a n white

/-- The left and right inner diagonals improve the finite-support bound for this seed. -/
theorem registered_white_duration (a n : ℕ) (white : ∀ k<n, Rule30.centerColumn (a+k)=false) :
    n ≤ 2*(a/2) :=
  single_seed_bound Rule30.state (fun _ _ => rfl) (fun _ => rfl) a n white

theorem registered_black_in_interval (a : ℕ) :
    ∃ t, a≤t ∧ t≤a+2*(a/2) ∧ Rule30.centerColumn t=true := by
  by_cases yes : ∃ t, a≤t ∧ t≤a+2*(a/2) ∧ Rule30.centerColumn t=true
  · exact yes
  apply False.elim
  have white : ∀ k<2*(a/2)+1, Rule30.centerColumn (a+k)=false := by
    intro k hk
    cases h : Rule30.centerColumn (a+k)
    · rfl
    · exact False.elim (yes ⟨a+k,by omega,by omega,h⟩)
  have b := registered_white_duration a (2*(a/2)+1) white
  omega

end Rule30WhiteGap
#print axioms Rule30WhiteGap.registered_condrey
#print axioms Rule30WhiteGap.registered_white_duration
#print axioms Rule30WhiteGap.registered_black_in_interval
