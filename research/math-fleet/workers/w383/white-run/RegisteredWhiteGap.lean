import FormalConjectures.Other.Rule30
import SeedWhite18
import SeedBlack22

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

/-- The two permanent-phase edge markers save eighteen rows throughout this range. -/
theorem registered_white_duration_sub_eighteen (a n : ℕ) (ha : 33≤a)
    (white : ∀ k<n, Rule30.centerColumn (a+k)=false) : n≤a-18 :=
  white_run_le_sub_eighteen Rule30.state (fun _ _ => rfl) (fun _ => rfl) a n ha white

/-- The known black checkerboard fiber contradicts any adjacent black pair;
the later pair in the finite edge certificate is always at offset at least 22. -/
theorem registered_black_duration_sub_twenty_two (a n : ℕ) (ha : 33≤a)
    (black : ∀ k<n, Rule30.centerColumn (a+k)=true) : n≤a-22 :=
  Rule30BlackGap.black_run_le_sub_twenty_two Rule30.state
    (fun _ _ => rfl) (fun _ => rfl) a n ha black

end Rule30WhiteGap
#print axioms Rule30WhiteGap.registered_condrey
#print axioms Rule30WhiteGap.registered_white_duration
#print axioms Rule30WhiteGap.registered_black_in_interval

#print axioms Rule30WhiteGap.registered_white_duration_sub_eighteen

#print axioms Rule30WhiteGap.registered_black_duration_sub_twenty_two
